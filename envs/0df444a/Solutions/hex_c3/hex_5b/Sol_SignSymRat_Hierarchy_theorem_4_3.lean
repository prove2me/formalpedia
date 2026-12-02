-- Prove2me | solution 1 for SignSymRat.Hierarchy.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:31:08.94552+00:00
-- url     : https://prove2.me/submissions/42986d73-5320-496f-add8-356b0b10bfcd

import Definitions.hex_02.hex_0f.Def_SignSymRat_Hierarchy_SignSym
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
private noncomputable def polyMap {n : ℕ} (K : Set (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => eval x.1 p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  map_one' := by ext x; simp
  map_mul' := by intro p q; ext x; simp
  map_zero' := by ext x; simp
  map_add' := by intro p q; ext x; simp
  commutes' := by intro r; ext x; simp

private theorem polyMap_sep {n : ℕ} (K : Set (Fin n → ℝ)) :
    (polyMap K).range.SeparatesPoints := by
  intro x y hxy
  have hi : ∃ i, x.1 i ≠ y.1 i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨i, hi⟩ := hi
  refine ⟨fun z : K => z.1 i, ⟨polyMap K (X i), ⟨X i, rfl⟩, ?_⟩, hi⟩
  ext z
  simp [polyMap]

private theorem polynomial_approx_below {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (f : K → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : K,
      f x - δ ≤ eval x.1 p ∧ eval x.1 p ≤ f x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polyMap K).range (polyMap_sep K) (fun x => f x - δ / 2)
    (hf.sub continuous_const) (δ / 2) (by positivity)
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p, fun x => ?_⟩
  have hx := hg x
  rw [← hp] at hx
  change ‖eval x.1 p - (f x - δ / 2)‖ < δ / 2 at hx
  rw [Real.norm_eq_abs, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

open SignSymRat.Hierarchy

private theorem sign_product {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, ((-1 : ℝ) ^ (r i).val) ^ α i) = (-1 : ℝ) ^ (pair r α).val := by
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hpair : ((∑ i : Fin n, (r i).val * α i : ℕ) : ZMod 2) = pair r α := by
    simp [pair, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [neg_one_pow_eq_pow_mod_two, ← ZMod.val_natCast 2, hpair]

private theorem theta_monomial {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) (c : ℝ) :
    theta r (monomial α c) = C ((-1 : ℝ) ^ (pair r α).val) * monomial α c := by
  unfold theta
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, sign_product]
  change C c * (C ((-1 : ℝ) ^ (pair r α).val) * _) = _
  ring

private theorem theta_fixed {n : ℕ} (r : Fin n → ZMod 2) (f : MvPolynomial (Fin n) ℝ)
    (h : ∀ α ∈ f.support, pair r α = 0) : theta r f = f := by
  conv_lhs => rw [f.as_sum]
  unfold theta
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro α hα
  change theta r (monomial α (coeff α f)) = _
  rw [theta_monomial, h α hα]
  simp

private theorem eval_theta {n : ℕ} (r : Fin n → ZMod 2)
    (f : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (theta r f) = eval (flip r x) f := by
  unfold theta
  rw [MvPolynomial.map_aeval]
  congr 1
  ext i <;> simp [SignSymRat.Hierarchy.flip]

private theorem flip_involutive {n : ℕ} (r : Fin n → ZMod 2) :
    Function.Involutive (flip r) := by
  intro x
  ext i
  dsimp [SignSymRat.Hierarchy.flip]
  have h : ((-1 : ℝ) ^ (r i).val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← mul_assoc, ← pow_two, h, one_mul]
private theorem signsymmetry_local {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hN : 2 ≤ N) (hA : P.Assumption11) :
    ∀ i : Fin N, ∀ r ∈ signSym (P.Aset i),
      flip r '' P.K = P.K ∧ theta r (P.p i) = P.p i ∧ theta r (P.q i) = P.q i := by
  classical
  intro i r hr
  have hpair := (Finset.mem_filter.mp hr).2
  have hps : (P.p i).support ⊆ P.Aset i := by
    intro α hα
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hα)
    · simp only [SRFO.Aset, hi, if_false, SRFO.Arest, Finset.mem_union]
      exact Or.inl (Or.inl hα)
  have hqs : (P.q i).support ⊆ P.Aset i := by
    intro α hα
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hα)
    · simp only [SRFO.Aset, hi, if_false, SRFO.Arest, Finset.mem_union]
      exact Or.inl (Or.inr hα)
  have hgs : ∀ j : Fin m, (P.g j).support ⊆ P.Aset i := by
    intro j α hα
    have hrest : ∀ k : Fin N, α ∈ P.Arest k := by
      intro k
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      apply Finset.mem_union_right
      let k : Fin N := ⟨1, by omega⟩
      have hk : k ≠ 0 := by
        intro heq
        have := congrArg Fin.val heq
        simp [k] at this
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, hrest k⟩
    · simpa only [SRFO.Aset, hi, if_false] using hrest i
  have hp : theta r (P.p i) = P.p i := theta_fixed r _ (fun α hα => hpair α (hps hα))
  have hq : theta r (P.q i) = P.q i := theta_fixed r _ (fun α hα => hpair α (hqs hα))
  have hg : ∀ j : Fin m, theta r (P.g j) = P.g j := by
    intro j
    exact theta_fixed r _ (fun α hα => hpair α (hgs j hα))
  have hflip : ∀ x ∈ P.K, flip r x ∈ P.K := by
    intro x hx j
    rw [← eval_theta, hg j]
    exact hx j
  refine ⟨?_, hp, hq⟩
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hflip x hx
  · intro y hy
    exact ⟨flip r y, hflip y hy, flip_involutive r y⟩
private theorem pair_add {n : ℕ} (r s : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    pair (r + s) α = pair r α + pair s α := by
  simp [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pair_sub {n : ℕ} (r s : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    pair (r - s) α = pair r α - pair s α := by
  simp [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem sign_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private theorem sign_sum_zero {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (α : Fin n →₀ ℕ) (hα : α ∉ symClosure A) :
    (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val) = 0 := by
  classical
  simp only [symClosure, Set.mem_setOf_eq, not_forall] at hα
  obtain ⟨r0, hα⟩ := hα
  have hr0 : r0 ∈ signSym A := by tauto
  have hp0 : pair r0 α ≠ 0 := by tauto
  have hval : (pair r0 α).val = 1 := by
    have hlt := (pair r0 α).val_lt
    have hne := (ZMod.val_eq_zero (pair r0 α)).not.mpr hp0
    omega
  have hperm : (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair (r + r0) α).val) =
      ∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val := by
    apply Finset.sum_bij (fun r _ => r + r0)
    · intro r hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro β hβ
      rw [pair_add, (Finset.mem_filter.mp hr).2 β hβ,
        (Finset.mem_filter.mp hr0).2 β hβ, add_zero]
    · intro r hr s hs hrs
      exact add_right_cancel hrs
    · intro r hr
      refine ⟨r - r0, ?_, sub_add_cancel r r0⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro β hβ
      rw [pair_sub, (Finset.mem_filter.mp hr).2 β hβ,
        (Finset.mem_filter.mp hr0).2 β hβ, sub_self]
    · intro r hr
      rfl
  have hneg : (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair (r + r0) α).val) =
      -(∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val) := by
    simp_rw [pair_add, sign_add, hval]
    simp
  linarith

private theorem theta_coeff {n : ℕ} (r : Fin n → ZMod 2)
    (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    coeff α (theta r f) = (-1 : ℝ) ^ (pair r α).val * coeff α f := by
  classical
  conv_lhs => rw [f.as_sum]
  unfold theta
  rw [map_sum, coeff_sum]
  change (∑ β ∈ f.support, coeff α (theta r (monomial β (coeff β f)))) = _
  simp_rw [theta_monomial, coeff_C_mul, coeff_monomial, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

private theorem symmetrization_local {n : ℕ} (A : Finset (Fin n →₀ ℕ)) :
    (∀ α : Fin n →₀ ℕ, α ∉ symClosure A →
      (∑ r ∈ signSym A, theta r (monomial α (1 : ℝ))) = 0) ∧
    (∀ h : MvPolynomial (Fin n) ℝ, SupportedIn (symClosure A) (symAvg A h)) := by
  classical
  constructor
  · intro α hα
    simp_rw [theta_monomial]
    rw [← Finset.sum_mul, ← map_sum, sign_sum_zero A α hα, map_zero, zero_mul]
  · intro h α hα
    by_contra hnot
    have hz : coeff α (symAvg A h) = 0 := by
      rw [symAvg, coeff_smul, coeff_sum]
      simp_rw [theta_coeff]
      rw [← Finset.sum_mul, sign_sum_zero A α hnot, zero_mul, smul_zero]
    exact (mem_support_iff.mp hα) hz
private theorem symmetric_approx_below {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) (δ : ℝ) (hδ : 0 < δ) (i : Fin N) (hi : i ≠ 0) :
    ∃ h : MvPolynomial (Fin n) ℝ,
      SupportedIn (symClosure (P.Aset i)) h ∧
      ∀ x ∈ P.K, eval x (P.p i) / eval x (P.q i) - δ ≤ eval x h ∧
        eval x h ≤ eval x (P.p i) / eval x (P.q i) := by
  classical
  have hi0 : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
  have hN : 2 ≤ N := by have := i.isLt; omega
  let f : P.K → ℝ := fun x => eval x.1 (P.p i) / eval x.1 (P.q i)
  have hf : Continuous f :=
    ((MvPolynomial.continuous_eval (P.p i)).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval (P.q i)).comp continuous_subtype_val)
      (fun x => ne_of_gt (hA.2 i x.1 x.2))
  obtain ⟨h, hh⟩ := polynomial_approx_below P.K hA.1 f hf δ hδ
  refine ⟨symAvg (P.Aset i) h, (symmetrization_local (P.Aset i)).2 h, ?_⟩
  intro x hx
  have hzero : (0 : Fin n → ZMod 2) ∈ signSym (P.Aset i) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro α hα
    simp [pair]
  have hcard : 0 < ((signSym (P.Aset i)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hzero⟩
  have hall : ∀ r ∈ signSym (P.Aset i),
      eval x (P.p i) / eval x (P.q i) - δ ≤ eval x (theta r h) ∧
      eval x (theta r h) ≤ eval x (P.p i) / eval x (P.q i) := by
    intro r hr
    have hs := signsymmetry_local P hN hA i r hr
    have hxflip : flip r x ∈ P.K := by
      rw [← hs.1]
      exact ⟨x, hx, rfl⟩
    have hp : eval (flip r x) (P.p i) = eval x (P.p i) := by
      rw [← eval_theta, hs.2.1]
    have hq : eval (flip r x) (P.q i) = eval x (P.q i) := by
      rw [← eval_theta, hs.2.2]
    have hb := hh ⟨flip r x, hxflip⟩
    change eval (flip r x) (P.p i) / eval (flip r x) (P.q i) - δ ≤ eval (flip r x) h ∧
      eval (flip r x) h ≤ eval (flip r x) (P.p i) / eval (flip r x) (P.q i) at hb
    rw [hp, hq] at hb
    rw [eval_theta]
    exact hb
  have heval : eval x (symAvg (P.Aset i) h) =
      (∑ r ∈ signSym (P.Aset i), eval x (theta r h)) / (signSym (P.Aset i)).card := by
    rw [symAvg, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_sum]
    ring
  rw [heval]
  constructor
  · apply (le_div_iff₀ hcard).2
    have hs := Finset.sum_le_sum (fun r hr => (hall r hr).1)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
  · apply (div_le_iff₀ hcard).2
    have hs := Finset.sum_le_sum (fun r hr => (hall r hr).2)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs

private theorem symmetric_le_obj {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (c : ℝ) (h : Fin N → MvPolynomial (Fin n) ℝ) (hh : P.SFeasible c h)
    (x : Fin n → ℝ) (hx : x ∈ P.K) : c ≤ P.obj x := by
  have h0 := hh.1 x hx
  have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i)) ≤
      ∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (P.p i) / eval x (P.q i) := by
    exact Finset.sum_le_sum (fun i hi => (hh.2 i (Finset.mem_erase.mp hi).1).1 x hx)
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i : Fin N => eval x (P.p i) / eval x (P.q i)) (Finset.mem_univ (0 : Fin N))
  dsimp [SRFO.obj]
  linarith

private theorem symmetric_of_gap {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) {c d : ℝ} (hcd : c < d)
    (hd : ∀ x ∈ P.K, d ≤ P.obj x) :
    ∃ h : Fin N → MvPolynomial (Fin n) ℝ, P.SFeasible c h := by
  classical
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let δ : ℝ := (d - c) / (N : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcd) hN
  have happr : ∀ i : Fin N, ∃ h : MvPolynomial (Fin n) ℝ, i ≠ 0 →
      SupportedIn (symClosure (P.Aset i)) h ∧ ∀ x ∈ P.K,
        eval x (P.p i) / eval x (P.q i) - δ ≤ eval x h ∧
        eval x h ≤ eval x (P.p i) / eval x (P.q i) := by
    intro i
    by_cases hi : i = 0
    · exact ⟨0, fun hn => (hn hi).elim⟩
    · obtain ⟨h, hh⟩ := symmetric_approx_below P hA δ hδ i hi
      exact ⟨h, fun _ => hh⟩
  choose h hh using happr
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin N),
        (eval x (P.p i) / eval x (P.q i) - δ)) ≤
        ∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i) := by
      exact Finset.sum_le_sum (fun i hi => ((hh i (Finset.mem_erase.mp hi).1).2 x hx).1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ.erase (0 : Fin N)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show (Finset.univ.erase (0 : Fin N)).card ≤ N from
        (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp))
    have hNd : (N : ℝ) * δ = d - c := by
      dsimp [δ]
      field_simp
    have hbudget : ((Finset.univ.erase (0 : Fin N)).card : ℝ) * δ ≤ d - c := by
      nlinarith [mul_le_mul_of_nonneg_right hcard hδ.le]
    have hsplit := Finset.sum_erase_add Finset.univ
      (fun i : Fin N => eval x (P.p i) / eval x (P.q i)) (Finset.mem_univ (0 : Fin N))
    have hd' := hd x hx
    dsimp [SRFO.obj] at hd'
    linarith
  · intro i hi
    exact ⟨fun x hx => ((hh i hi).2 x hx).2, (hh i hi).1⟩

theorem solution {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) : P.rhoS = P.rho := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨c, ⟨h, hh⟩, rfl⟩
    apply le_iInf
    intro x
    apply le_iInf
    intro hx
    exact EReal.coe_le_coe (symmetric_le_obj P c h hh x hx)
  · by_contra! h
    obtain ⟨c, hc, hcρ⟩ := EReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨d, hcd, hdρ⟩ := EReal.lt_iff_exists_real_btwn.mp hcρ
    have hd : ∀ x ∈ P.K, d ≤ P.obj x := by
      intro x hx
      apply EReal.coe_le_coe_iff.mp
      exact hdρ.le.trans (iInf_le_of_le x (iInf_le_of_le hx le_rfl))
    obtain ⟨hp, hhp⟩ := symmetric_of_gap P hA (EReal.coe_lt_coe_iff.mp hcd) hd
    have hcD : (c : EReal) ≤ P.rhoS := le_sSup ⟨c, ⟨hp, hhp⟩, rfl⟩
    exact (not_le_of_gt hc) hcD
