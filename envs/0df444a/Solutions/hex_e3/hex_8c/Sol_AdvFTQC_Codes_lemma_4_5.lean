-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:29:31.073487+00:00
-- url     : https://prove2.me/submissions/9bda65b7-f299-4b6a-be49-112fec0f8994

import Mathlib
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode
import Theorems.hex_d9.hex_9b.Thm_AdvFTQC_Codes_lemma_4_4

open AdvFTQC.Codes

namespace L45

open MvPolynomial

lemma mem_polySpace_iff {F : Type*} [Field F] {u : ℕ} (M : Set (Fin u → ℝ))
    (p : MvPolynomial (Fin u) F) :
    p ∈ polySpace F M ↔ ∀ e ∈ p.support, (fun i => ((e i : ℕ) : ℝ)) ∈ M := by
  unfold polySpace
  rw [mem_restrictSupport_iff]
  exact ⟨fun h e he => h he, fun h e he => h e he⟩

/-- Part 1: a nonzero polynomial of bounded individual degrees vanishing on `S`. -/
lemma part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {u : ℕ}
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined)
    (S : Finset (∀ i, D.E i)) (hS : S.card < ∏ i, (D.ℓ i - (D.A i).card + 1)) :
    ∃ g ∈ polySpaceVanishing F
        (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
        (D.point '' (S : Set (∀ i, D.E i))), g ≠ 0 := by
  classical
  set m : Fin u → ℕ := fun i => D.ℓ i - (D.A i).card with hm
  let emb : (∀ i, Fin (m i + 1)) → (Fin u →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => ((e i : ℕ)))
  have hembapp : ∀ e i, emb e i = ((e i : ℕ)) := fun e i => rfl
  have hemb : Function.Injective emb := by
    intro e e' h
    funext i
    have := congrArg (fun f : Fin u →₀ ℕ => f i) h
    simp only [hembapp] at this
    exact Fin.ext this
  let poly : ((∀ i, Fin (m i + 1)) → F) →ₗ[F] MvPolynomial (Fin u) F :=
    { toFun := fun c => ∑ e, monomial (emb e) (c e)
      map_add' := by
        intro c d
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [smul_monomial, smul_eq_mul] }
  let Φ := (evalAt F (fun x : (↥S) => D.point x)).comp poly
  have hdim : Module.finrank F (↥S → F) <
      Module.finrank F ((∀ i, Fin (m i + 1)) → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_pi]
    simp only [Fintype.card_fin, Fintype.card_coe]
    exact hS
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨poly c, ?_, ?_⟩
  · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_polySpace_iff]
      intro e he
      have hsupp := support_sum (s := Finset.univ) (f := fun e => monomial (emb e) (c e)) he
      rw [Finset.mem_biUnion] at hsupp
      obtain ⟨e', _, he'⟩ := hsupp
      have hee : e = emb e' := by
        have := support_monomial_subset he'
        simpa using this
      subst hee
      intro i _
      simp only [hembapp]
      have hk := (hD i).2.2.1
      refine ⟨by positivity, ?_⟩
      have h1 : ((e' i : ℕ) : ℝ) ≤ (m i : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (e' i).isLt
      have h2 : (m i : ℝ) = (D.ℓ i : ℝ) - (D.A i).card := by
        rw [hm]
        push_cast [Nat.cast_sub hk]
        ring
      linarith
    · rw [Submodule.mem_iInf]
      intro a
      rw [Submodule.mem_iInf]
      intro ha
      obtain ⟨x, hx, rfl⟩ := ha
      rw [LinearMap.mem_ker]
      have := congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩
      simpa [Φ, evalAt, coe_aeval_eq_eval] using this
  · intro h0
    apply hc0
    funext e0
    have := congrArg (coeff (emb e0)) h0
    simp only [poly, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single e0] at this
    · simpa using this
    · intro e _ he
      rw [if_neg (fun h => he (hemb h))]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The univariate Lagrange basis polynomial for the node `c` of `A`, in the variable `X i`. -/
noncomputable def lag {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (i : Fin u) (A : Finset F)
    (c : F) : MvPolynomial (Fin u) F :=
  ∏ b ∈ A.erase c, (C (c - b)⁻¹ * (X i - C b))

lemma eval_lag_self {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (i : Fin u) (A : Finset F)
    (c : F) (a : Fin u → F) (ha : a i = c) : eval a (lag i A c) = 1 := by
  unfold lag
  rw [map_prod]
  apply Finset.prod_eq_one
  intro b hb
  have hbc : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hb))
  simp only [map_mul, eval_C, map_sub, eval_X, ha]
  exact inv_mul_cancel₀ hbc

lemma eval_lag_ne {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (i : Fin u) (A : Finset F)
    (c : F) (a : Fin u → F) (hai : a i ∈ A) (hne : a i ≠ c) : eval a (lag i A c) = 0 := by
  unfold lag
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hai⟩)
  simp

lemma degreeOf_lag {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (i j : Fin u) (A : Finset F)
    (c : F) : degreeOf j (lag i A c) ≤ if j = i then (A.erase c).card else 0 := by
  unfold lag
  refine (degreeOf_prod_le _ _ _).trans ?_
  have h : ∀ b ∈ A.erase c, degreeOf j (C (c - b)⁻¹ * (X i - C b) : MvPolynomial (Fin u) F) ≤
      if j = i then 1 else 0 := by
    intro b _
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    refine (degreeOf_sub_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_C]
    split_ifs <;> simp
  calc ∑ b ∈ A.erase c, degreeOf j (C (c - b)⁻¹ * (X i - C b) : MvPolynomial (Fin u) F)
      ≤ ∑ b ∈ A.erase c, (if j = i then 1 else 0) := Finset.sum_le_sum h
    _ = if j = i then (A.erase c).card else 0 := by split_ifs <;> simp

/-- The Lagrange basis polynomial of the grid `∏ᵢ Aᵢ` at the node `a`. -/
noncomputable def lagGrid {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (a : Fin u → F) : MvPolynomial (Fin u) F :=
  ∏ i, lag i (A i) (a i)

lemma eval_lagGrid {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (a a' : Fin u → F) (ha' : ∀ i, a' i ∈ A i) :
    eval a' (lagGrid A a) = if a' = a then 1 else 0 := by
  unfold lagGrid
  rw [map_prod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one (fun i _ => eval_lag_self i (A i) (a' i) a' rfl)
  · have : ∃ i, a' i ≠ a i := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (eval_lag_ne i (A i) (a i) a' (ha' i) hi)

lemma degreeOf_lagGrid {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (a : Fin u → F) (ha : ∀ i, a i ∈ A i) (j : Fin u) :
    degreeOf j (lagGrid A a) ≤ (A j).card - 1 := by
  unfold lagGrid
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc ∑ i, degreeOf j (lag i (A i) (a i))
      ≤ ∑ i, (if j = i then ((A i).erase (a i)).card else 0) :=
        Finset.sum_le_sum (fun i _ => degreeOf_lag i j (A i) (a i))
    _ = ((A j).erase (a j)).card := by
        rw [Finset.sum_ite_eq]
        simp
    _ = (A j).card - 1 := Finset.card_erase_of_mem (ha j)

/-- Lagrange interpolation on the grid `∏ᵢ Aᵢ`. -/
noncomputable def interp {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (v : (Fin u → F) → F) : MvPolynomial (Fin u) F :=
  ∑ a ∈ Fintype.piFinset A, C (v a) * lagGrid A a

lemma eval_interp {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (v : (Fin u → F) → F) (a' : Fin u → F) (ha' : ∀ i, a' i ∈ A i) :
    eval a' (interp A v) = v a' := by
  unfold interp
  rw [map_sum]
  simp only [map_mul, eval_C, eval_lagGrid A _ a' ha', mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Fintype.mem_piFinset.mpr ha')]

lemma degreeOf_interp {F : Type*} [Field F] [DecidableEq F] {u : ℕ} (A : Fin u → Finset F)
    (v : (Fin u → F) → F) (j : Fin u) :
    degreeOf j (interp A v) ≤ (A j).card - 1 := by
  unfold interp
  refine (degreeOf_sum_le _ _ _).trans ?_
  apply Finset.sup_le
  intro a ha
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  exact degreeOf_lagGrid A a (Fintype.mem_piFinset.mp ha) j

/-- Part 2: the distance bound. -/
lemma part2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined)
    (g : Finset (∀ i, D.E i) → MvPolynomial (Fin u) F)
    (hg : ∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        g S ∈ polySpaceVanishing F
            (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
            (D.point '' (S : Set (∀ i, D.E i))) ∧ g S ≠ 0)
    (hgA : ∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        ∀ a ∈ D.setA, MvPolynomial.eval a (g S) ≠ 0) :
    ((∏ i, (D.ℓ i - (D.A i).card + 1) : ℕ) : ℕ∞) ≤ D.code.xDistance := by
  classical
  obtain ⟨h44a, h44b⟩ := lemma_4_4 u hu D hD
  unfold CSSCode.xDistance
  refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
  by_contra hlt
  push Not at hlt
  have hlt' : hammingNorm c < ∏ i, (D.ℓ i - (D.A i).card + 1) := by exact_mod_cast hlt
  apply hnot
  set S : Finset (∀ i, D.E i) := Finset.univ.filter (fun x => c x ≠ 0) with hSdef
  have hS : S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) := hlt'
  obtain ⟨hgS, hg0⟩ := hg S hS
  have hgA' := hgA S hS
  set gS := g S with hgSdef
  -- `c` is orthogonal to `C_Z ∩ C_X^⊥`
  have horth : ∀ w ∈ D.code.CZ ⊓ dual D.code.CX, c ⬝ᵥ w = 0 := by
    intro w hw
    obtain ⟨hwZ, hwX⟩ := Submodule.mem_inf.mp hw
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp hc
    rw [add_dotProduct]
    have h1 : y ⬝ᵥ w = 0 := by
      rw [dotProduct_comm]
      exact hwX y hy
    have h2 : z' ⬝ᵥ w = 0 := hz' w hwZ
    rw [h1, h2, add_zero]
  -- membership in the dual of `C_Z`
  show ∀ z ∈ D.code.CZ, c ⬝ᵥ z = 0
  intro z hz
  rw [h44a] at hz
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hy
  -- the interpolant
  set v : (Fin u → F) → F := fun a => eval a f / eval a gS with hv
  set hI := interp D.A v with hhI
  set q := f - gS * hI with hq
  have hdegf : ∀ i, degreeOf i f ≤ D.ℓ i - 1 := by
    intro i
    rw [degreeOf_le_iff]
    intro e he
    have := (mem_polySpace_iff _ f).mp hf e he i (Set.mem_univ i)
    have h2 : ((e i : ℕ) : ℝ) < (D.ℓ i : ℝ) := this.2
    have h3 : e i < D.ℓ i := by exact_mod_cast h2
    omega
  have hdegg : ∀ i, degreeOf i gS ≤ D.ℓ i - (D.A i).card := by
    intro i
    rw [degreeOf_le_iff]
    intro e he
    have := (mem_polySpace_iff _ gS).mp (Submodule.mem_inf.mp hgS).1 e he i (Set.mem_univ i)
    have h2 : ((e i : ℕ) : ℝ) ≤ (D.ℓ i : ℝ) - (D.A i).card := this.2
    have hk := (hD i).2.2.1
    have h3 : ((e i : ℕ) : ℝ) ≤ ((D.ℓ i - (D.A i).card : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]
      exact h2
    exact_mod_cast h3
  have hdegprod : ∀ i, degreeOf i (gS * hI) ≤ D.ℓ i - 1 := by
    intro i
    by_cases hne : ∀ j, (D.A j).Nonempty
    · have hk1 : 1 ≤ (D.A i).card := Finset.card_pos.mpr (hne i)
      have hk := (hD i).2.2.1
      refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 : degreeOf i gS + degreeOf i hI ≤
          (D.ℓ i - (D.A i).card) + ((D.A i).card - 1) :=
        add_le_add (hdegg i) (degreeOf_interp D.A v i)
      have h2 : (D.ℓ i - (D.A i).card) + ((D.A i).card - 1) = D.ℓ i - 1 := by omega
      rw [h2] at h1
      exact h1
    · push Not at hne
      obtain ⟨j, hj⟩ := hne
      have hempty : Fintype.piFinset D.A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [Fintype.mem_piFinset] at ha
        have := ha j
        rw [hj] at this
        simp at this
      have hI0 : hI = 0 := by
        rw [hhI]
        unfold interp
        rw [hempty, Finset.sum_empty]
      rw [hI0, mul_zero, degreeOf_zero]
      exact Nat.zero_le _
  have hqmem : q ∈ polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_polySpace_iff]
      intro e he i _
      have hdq : degreeOf i q ≤ D.ℓ i - 1 :=
        (degreeOf_sub_le _ _ _).trans (max_le (hdegf i) (hdegprod i))
      have hei : e i ≤ degreeOf i q := (degreeOf_le_iff.mp le_rfl) e he
      have hl := (hD i).1
      refine ⟨by positivity, ?_⟩
      have : e i < D.ℓ i := by omega
      show ((e i : ℕ) : ℝ) < (D.ℓ i : ℝ)
      exact_mod_cast this
    · rw [Submodule.mem_iInf]
      intro a
      rw [Submodule.mem_iInf]
      intro ha
      rw [LinearMap.mem_ker]
      have ha' : ∀ i, a i ∈ D.A i := fun i => ha i (Set.mem_univ i)
      have hga : eval a gS ≠ 0 := hgA' a ha
      change eval a q = 0
      rw [hq, map_sub, map_mul, hhI, eval_interp D.A v a ha', hv]
      field_simp
      ring
  -- split `f = q + g_S h`
  have hw : hadamardMul D.tensorWeight (evalAt F D.point q) ∈ D.code.CZ ⊓ dual D.code.CX := by
    rw [h44b]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hqmem)
  have hzero : c ⬝ᵥ hadamardMul D.tensorWeight (evalAt F D.point (gS * hI)) = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro x _
    by_cases hcx : c x = 0
    · rw [hcx, zero_mul]
    · have hxS : x ∈ S := by
        rw [hSdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hcx⟩
      have hvan := (Submodule.mem_inf.mp hgS).2
      rw [Submodule.mem_iInf] at hvan
      have := hvan (D.point x)
      rw [Submodule.mem_iInf] at this
      have h0 := LinearMap.mem_ker.mp (this ⟨x, hxS, rfl⟩)
      change eval (D.point x) gS = 0 at h0
      simp only [hadamardMul, evalAt, LinearMap.coe_mk, AddHom.coe_mk, map_mul, h0, zero_mul,
        mul_zero]
  have hsplit : f = q + gS * hI := by rw [hq]; ring
  rw [hsplit, map_add, map_add, dotProduct_add, horth _ hw, hzero, add_zero]

end L45

theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
      ∃ g ∈ polySpaceVanishing F
          (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
          (D.point '' (S : Set (∀ i, D.E i))), g ≠ 0) ∧
    ∀ g : Finset (∀ i, D.E i) → MvPolynomial (Fin u) F,
      (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        g S ∈ polySpaceVanishing F
            (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
            (D.point '' (S : Set (∀ i, D.E i))) ∧ g S ≠ 0) →
      (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        ∀ a ∈ D.setA, MvPolynomial.eval a (g S) ≠ 0) →
      ((∏ i, (D.ℓ i - (D.A i).card + 1) : ℕ) : ℕ∞) ≤ D.code.xDistance :=
  ⟨fun S hS => L45.part1 D hD S hS, fun g hg hgA => L45.part2 u hu D hD g hg hgA⟩
