-- Prove2me | solution 1 for CompressedSensingRadar.matrix_recovery_guaranteed_noise
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:52:45.09839+00:00
-- url     : https://prove2.me/submissions/16a1809f-767a-4c2d-a94c-b63337be0980

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) (K : ℕ)
    (s : Fin (N ^ 2) → ℂ) (hs : IsSparse K s) (ε T : ℝ) (hT : 0 < T)
    (hK : (K : ℝ) < (Real.sqrt N + 1) / 2 / (1 + 2 * ε * N / T))
    (e : Fin N → ℂ) (he : ∀ n, ‖e n‖ ≤ ε) (sstar : Fin (N ^ 2) → ℂ)
    (hstar : IsNoisyBPSolution (gaborDict N (alltop N))
      ((tfSynth N s).mulVec (alltop N) + e) ε sstar) :
    norm1 (s - sstar) ≤ T := by
  classical
  have observation (s : Fin (N^2) → ℂ) (f : Fin N → ℂ) :
      (tfSynth N s).mulVec f = (gaborDict N f).mulVec s := by
    ext p
    rw [tfSynth, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨hu,hc⟩ := geometry N hN h5
  refine stability N _ hu K s hs ε T hT ?_ e he sstar (by simpa only [observation] using hstar)
  rw [hc]
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN.pos)
  have he' : 0 ≤ ε := (norm_nonneg _).trans (he ⟨0, hN.pos⟩)
  have hd : 0 < 1 + 2 * ε * N / T := by positivity
  have hd' : 0 < 2 * (1 / Real.sqrt N) + 4 * ε * Real.sqrt N / T := by positivity
  convert hK using 1
  field_simp
  have ht := Real.sq_sqrt (Nat.cast_nonneg N)
  ring_nf
  nlinarith only [ht, congrArg (fun z => ε*z) ht, congrArg (fun z => ε*Real.sqrt N*z) ht]
where
  geometry (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) : HasUnitAtoms (gaborDict N (alltop N)) ∧ coherence (gaborDict N (alltop N)) = 1 / Real.sqrt N := by
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN.pos
    have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hn
    have modulus (n : Fin N) : ‖alltop N n‖ = (Real.sqrt N)⁻¹ := by
      have phase : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℕ)^3 : ℂ) / N =
          ((2 * Real.pi * (n : ℝ)^3 / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [alltop, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have normalized : norm2 (alltop N) = 1 := by
      rw [norm2, Real.sqrt_eq_one]
      simp_rw [modulus, inv_pow, Real.sq_sqrt hn.le]
      simp [hn.ne']
    letI : Fact N.Prime := ⟨hN⟩
    letI : NeZero N := ⟨hN.ne_zero⟩
    let χ := ZMod.stdAddChar (N := N)
    have neg (x : ZMod N) : star (χ x) = χ (-x) := by
      rw [χ.map_neg_eq_inv, Complex.inv_eq_conj]
      · rfl
      · exact Circle.norm_coe _
    have linear (t : ZMod N) : ∑ i, χ (t*i) = if t=0 then (N:ℂ) else 0 := by
      split_ifs with h
      · simp [h, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
    have quad (a b c : ZMod N) (ha : a ≠ 0) : ‖∑ p, χ (a*p^2+b*p+c)‖ = Real.sqrt N := by
      let F (p : ZMod N) := a*p^2+b*p+c
      let z := ∑ p, χ (F p)
      have htwo : (2 : ZMod N) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using hz)
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
      have energy : star z * z = (N : ℂ) := calc
        star z * z = ∑ q : ZMod N, ∑ p : ZMod N, χ (-F q + F p) := by
          simp [z, Finset.sum_mul, Finset.mul_sum, star_sum, neg, χ.map_add_eq_mul]
          exact Finset.sum_comm
        _ = ∑ q : ZMod N, ∑ d : ZMod N, χ (-F q + F (d+q)) := by
          apply Finset.sum_congr rfl
          intro q _
          exact (Equiv.sum_comp (Equiv.addRight q) (fun p => χ (-F q + F p))).symm
        _ = ∑ d : ZMod N, χ (a*d^2+b*d) * (∑ q, χ ((2*a*d)*q)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          rw [← χ.map_add_eq_mul]; congr 1; dsimp [F]; ring
        _ = N := by simp [linear, mul_eq_zero, htwo, ha, mul_ite]
      have hsq : ‖z‖^2 = (N : ℝ) := by
        apply Complex.ofReal_injective
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        exact_mod_cast energy
      exact (Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg Real.sqrt hsq)
    let E := ZMod.finEquiv N
    have eval (m : ℕ) : χ (m : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * m / N) := by
      simpa [χ] using ZMod.stdAddChar_coe (N := N) (m : ℤ)
    have castE (p : Fin N) : E p = (p.val : ZMod N) := by
      have key (m : ℕ) [NeZero m] (q : Fin m) : ZMod.finEquiv m q = (q.val : ZMod m) := by
        cases m with
        | zero => exact Fin.elim0 q
        | succ m => exact (Fin.cast_val_eq_self q).symm
      exact key N p
    let A : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹
    have atomPhase (k j p : Fin N) : blockAtom N (alltop N) k j p =
        A * χ ((E p + E k)^3 + E p * E j) := by
      rw [χ.map_add_eq_mul, ← map_add, castE, castE, castE, ← Nat.cast_pow, ← Nat.cast_mul,
        eval, eval]
      simp only [blockAtom, alltop, omega, A, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_mul]
      rw [mul_assoc]
      congr 2
      congr 1
      ring
    have pref : star A * A = ((N : ℂ)⁻¹) := by
      have hsq : ((Real.sqrt N : ℝ) : ℂ)^2 = N := by exact_mod_cast Real.sq_sqrt hn.le
      simp [A, Complex.star_def, ← mul_inv, ← sq, hsq]
    have innerSum (k j k' j' : Fin N) :
        ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k' j') =
        (N : ℂ)⁻¹ * ∑ p : ZMod N, χ (((p + E k')^3+p*E j')-((p+E k)^3+p*E j)) := by
      rw [← Equiv.sum_comp E.toEquiv, Finset.mul_sum]
      unfold ip
      apply Finset.sum_congr rfl
      intro p _
      let u := (E p + E k)^3 + E p * E j
      let v := (E p + E k')^3 + E p * E j'
      rw [atomPhase, atomPhase]
      change star (A * χ u) * (A * χ v) = _ * χ (v - u)
      rw [star_mul', neg, sub_eq_add_neg, χ.map_add_eq_mul v (-u), ← pref]
      ring
    have same (k j j' : Fin N) :
        ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k j')‖ = if j=j' then 1 else 0 := by
      rw [innerSum]
      simp_rw [show ∀ p : ZMod N, ((p + E k)^3+p*E j')-((p+E k)^3+p*E j) =
        (E j' - E j)*p from fun p => by ring, linear]
      by_cases h : j = j'
      · subst j'; simp [hN.ne_zero]
      · simp [sub_ne_zero.mpr (E.injective.ne (Ne.symm h)), h]
    have diff (k k' : Fin N) (hk : k ≠ k') (j j' : Fin N) :
        ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k' j')‖ = 1 / Real.sqrt N := by
      have h3 : (3 : ZMod N) ≠ 0 := by
        intro hz
        have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 N).mp (by simpa using hz))
        omega
      have poly (p : ZMod N) : ((p + E k')^3+p*E j')-((p+E k)^3+p*E j) =
        (3*(E k'-E k))*p^2 + (3*(E k'^2-E k^2)+E j'-E j)*p + (E k'^3-E k^3) := by ring
      rw [innerSum, norm_mul]
      simp_rw [poly]
      rw [quad _ _ _ (mul_ne_zero h3 (sub_ne_zero.mpr (E.injective.ne hk.symm))), norm_inv, Complex.norm_natCast]
      field_simp; nlinarith [Real.sq_sqrt hn.le]

    open Matrix Fin.NatCast in
    exact (by
      have g_shift1 (n : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) :
          (shiftMat (n+1) *ᵥ f) p = f (p - 1) := by
        simp only [mulVec, dotProduct, shiftMat]
        rw [Finset.sum_eq_single (p - 1)]
        · have : (p : ℕ) = (((p - 1 : Fin (n+1)) : ℕ) + 1) % (n+1) := by
            have h := congrArg Fin.val (sub_add_cancel p 1)
            rw [Fin.val_add] at h
            simp only [Fin.val_one', Nat.add_mod_mod] at h
            exact h.symm
          rw [if_pos this, one_mul]
        · intro q _ hq
          rw [if_neg, zero_mul]
          intro h
          apply hq
          have : p = q + 1 := by
            ext; rw [Fin.val_add]; simpa [Fin.val_one', Nat.add_mod_mod] using h
          rw [this, add_sub_cancel_right]
        · simp

      have g_shift (n : ℕ) (s : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) :
          (shiftMat (n+1) ^ s *ᵥ f) p = f (p - (s : Fin (n+1))) := by
        induction s generalizing f with
        | zero => simp
        | succ s ih =>
          rw [pow_succ, ← mulVec_mulVec, ih, g_shift1]
          congr 1; rw [Nat.cast_succ, sub_sub]

      have g_entry (n : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) (i : Fin ((n+1)^2)) :
          gaborDict (n+1) f p i =
            (omega (n+1) ^ (p : ℕ)) ^ ((i : ℕ) % (n+1)) * f (p - (((i : ℕ) / (n+1) : ℕ) : Fin (n+1))) := by
        simp only [gaborDict, tfShift, modMat, ← mulVec_mulVec, diagonal_pow, mulVec_diagonal, g_shift]
        simp [Pi.pow_apply]

      obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
      let e : Fin (n+1) × Fin (n+1) ≃ Fin ((n+1)^2) := finProdFinEquiv.trans (finCongr (sq (n+1)).symm)
      have hev : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) = x.2 + (n+1) * x.1 := fun x => by
        simp [e, finProdFinEquiv_apply_val]
      have hmod : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) % (n+1) = x.2 := fun x => by
        rw [hev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
      have hdiv : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) / (n+1) = x.1 := fun x => by
        rw [hev, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt x.2.isLt, zero_add]
      let D := gaborDict (n+1) (alltop (n+1))
      have col (x : Fin (n+1) × Fin (n+1)) : atom D (e x) = blockAtom (n+1) (alltop (n+1)) (-x.1) x.2 := by
        funext p
        simp [D, atom, g_entry, blockAtom, hmod, hdiv, ← pow_mul, sub_eq_add_neg, mul_comm]
      have pair (i j : Fin ((n+1)^2)) (hij : i ≠ j) : ‖ip (atom D i) (atom D j)‖ ≤ 1 / Real.sqrt (n+1 : ℕ) := by
        obtain ⟨x,rfl⟩ := e.surjective i
        obtain ⟨y,rfl⟩ := e.surjective j
        rw [col,col]
        by_cases h : x.1 = y.1
        · have h' : x.2 ≠ y.2 := fun hh => hij (congrArg e (Prod.ext h hh))
          rw [h, same, if_neg h']; positivity
        · exact (diff _ _ (neg_injective.ne h) _ _).le
      constructor
      · intro i
        obtain ⟨x,rfl⟩ := e.surjective i
        change norm2 (atom D (e x)) = 1
        rw [col]
        unfold norm2
        have wnorm : ‖omega (n+1)‖ = 1 :=
          (show IsPrimitiveRoot (omega (n+1)) (n+1) from by
            unfold omega; exact_mod_cast Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)).norm'_eq_one (Nat.succ_ne_zero n)
        simp only [blockAtom,norm_mul,norm_pow,wnorm,one_pow,mul_one,modulus]
        rw [Real.sqrt_eq_one, inv_pow, Real.sq_sqrt hn.le]
        simp [show (n:ℝ)+1 ≠ 0 by positivity]
      apply le_antisymm
      · unfold coherence
        exact Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le (pair i j) (by positivity)) (by positivity)) (by positivity)
      · let a : Fin (n+1) × Fin (n+1) := (0,0)
        let b : Fin (n+1) × Fin (n+1) := (⟨1, by omega⟩,0)
        have hab : a.1 ≠ b.1 := by intro hh; have := congrArg Fin.val hh; simp [a,b] at this
        have hne : e a ≠ e b := fun hh => hab (congrArg Prod.fst (e.injective hh))
        have hp := diff (-a.1) (-b.1) (neg_injective.ne hab) a.2 b.2
        rw [← col a, ← col b] at hp
        rw [← hp]
        unfold coherence
        apply le_ciSup_of_le (Set.finite_range _).bddAbove (e a)
        apply le_ciSup_of_le (Set.finite_range _).bddAbove (e b)
        exact le_ciSup (f := fun (_ : e a ≠ e b) => ‖ip (atom D (e a)) (atom D (e b))‖) (Set.finite_range _).bddAbove hne)
  stability (N : ℕ) (Φ : Matrix (Fin N) (Fin (N ^ 2)) ℂ) (hΦ : HasUnitAtoms Φ)
      (K : ℕ) (s : Fin (N ^ 2) → ℂ) (hs : IsSparse K s) (ε T : ℝ) (hT : 0 < T)
      (hK : (K : ℝ) < (1 + coherence Φ) / (2 * coherence Φ + 4 * ε * Real.sqrt N / T))
      (e : Fin N → ℂ) (he : ∀ n, ‖e n‖ ≤ ε) (sstar : Fin (N ^ 2) → ℂ)
      (hstar : IsNoisyBPSolution Φ (Φ.mulVec s + e) ε sstar) :
      norm1 (s - sstar) ≤ T := by
    classical
    set h : Fin (N ^ 2) → ℂ := s - sstar
    set S : Finset (Fin (N ^ 2)) := {i | s i ≠ 0}.toFinset
    have hS_card : S.card ≤ K := by
      have hs' := hs
      unfold IsSparse suppCard at hs'
      rwa [Set.ncard_eq_toFinset_card'] at hs'
    have h_feas : ∀ n, ‖(Φ.mulVec s - (Φ.mulVec s + e)) n‖ ≤ ε := fun n => by
      have hsub : (Φ.mulVec s - (Φ.mulVec s + e)) n = -e n := by
        simp [Pi.sub_apply, Pi.add_apply]
      rw [hsub, norm_neg]
      exact he n
    have h_norm1_le : norm1 sstar ≤ norm1 s := hstar.2 s h_feas
    have h_s_compl : ∑ i ∈ Sᶜ, ‖s i‖ = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : s i = 0 := by
        simpa [S] using Finset.mem_compl.mp hi
      simp [hi']
    have h_s_sum : norm1 s = ∑ i ∈ S, ‖s i‖ := by
      unfold norm1
      rw [← Finset.sum_add_sum_compl S (fun i => ‖s i‖), h_s_compl, add_zero]
    have h_sstar_sum : norm1 sstar = ∑ i ∈ S, ‖sstar i‖ + ∑ i ∈ Sᶜ, ‖sstar i‖ := by
      unfold norm1
      exact (Finset.sum_add_sum_compl S (fun i => ‖sstar i‖)).symm
    have h_h_compl : ∑ i ∈ Sᶜ, ‖h i‖ = ∑ i ∈ Sᶜ, ‖sstar i‖ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : s i = 0 := by
        simpa [S] using Finset.mem_compl.mp hi
      have hh : h i = -sstar i := by
        simp [h, Pi.sub_apply, hi']
      rw [hh, norm_neg]
    have h_S_tri : ∑ i ∈ S, ‖s i‖ ≤ ∑ i ∈ S, ‖sstar i‖ + ∑ i ∈ S, ‖h i‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h_eq : s i = sstar i + h i := by
        simp [h, Pi.sub_apply]
      simpa [← h_eq] using norm_add_le (sstar i) (h i)
    have h_cone : norm1 h ≤ 2 * ∑ i ∈ S, ‖h i‖ := by
      have h_h_sum : norm1 h = ∑ i ∈ S, ‖h i‖ + ∑ i ∈ Sᶜ, ‖h i‖ := by
        unfold norm1
        exact (Finset.sum_add_sum_compl S (fun i => ‖h i‖)).symm
      linarith
    by_cases hN : N = 0
    · subst hN
      have h0 : norm1 h = 0 := by
        unfold norm1
        exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
      linarith
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    by_cases hK0 : K = 0
    · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hK0 ▸ hS_card))
      have hsum0 : ∑ i ∈ S, ‖h i‖ = 0 := by rw [hS_empty, Finset.sum_empty]
      linarith
    have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
    have hε_nonneg : 0 ≤ ε := le_trans (norm_nonneg _) (he ⟨0, hN_pos⟩)
    have hμ_nonneg : 0 ≤ coherence Φ := by
      unfold coherence
      refine Real.iSup_nonneg fun i => Real.iSup_nonneg fun i' => Real.iSup_nonneg fun _ => ?_
      exact norm_nonneg _
    have hb3 : ∀ i i' : Fin (N ^ 2), BddAbove (Set.range fun (_ : i ≠ i') => ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun i i' => ⟨‖ip (atom Φ i) (atom Φ i')‖, by rintro _ ⟨_, rfl⟩; rfl⟩
    have hb2 : ∀ i : Fin (N ^ 2), BddAbove (Set.range fun i' => ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun _ => (Set.finite_range _).bddAbove
    have hb1 : BddAbove (Set.range fun i : Fin (N ^ 2) => ⨆ i', ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      (Set.finite_range _).bddAbove
    have hμ_le : ∀ i i' : Fin (N ^ 2), i ≠ i' → ‖ip (atom Φ i) (atom Φ i')‖ ≤ coherence Φ := by
      intro i i' hne
      unfold coherence
      refine le_ciSup_of_le hb1 i ?_
      refine le_ciSup_of_le (hb2 i) i' ?_
      exact le_ciSup (hb3 i i') hne
    have h_res_pt : ∀ n : Fin N, ‖(Φ.mulVec h) n‖ ≤ 2 * ε := fun n => by
      have h_eq : (Φ.mulVec h) n = -((Φ.mulVec sstar - (Φ.mulVec s + e)) n) - e n := by
        simp only [h, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]
        ring
      calc ‖(Φ.mulVec h) n‖
        _ = ‖-((Φ.mulVec sstar - (Φ.mulVec s + e)) n) - e n‖ := by rw [h_eq]
        _ ≤ ‖-((Φ.mulVec sstar - (Φ.mulVec s + e)) n)‖ + ‖e n‖ := norm_sub_le _ _
        _ = ‖(Φ.mulVec sstar - (Φ.mulVec s + e)) n‖ + ‖e n‖ := by rw [norm_neg]
        _ ≤ ε + ε := add_le_add (hstar.1 n) (he n)
        _ = 2 * ε := by ring
    have h_res_norm2 : norm2 (Φ.mulVec h) ≤ 2 * ε * Real.sqrt N := by
      unfold norm2
      have h_sum_sq : ∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2 ≤ (2 * ε * Real.sqrt N) ^ 2 := by
        calc ∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2
          _ ≤ ∑ _n : Fin N, (2 * ε) ^ 2 := by
              refine Finset.sum_le_sum fun n _ => ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (h_res_pt n) 2
          _ = (N : ℝ) * (2 * ε) ^ 2 := by simp
          _ = (2 * ε * Real.sqrt N) ^ 2 := by
              rw [mul_pow (2 * ε) (Real.sqrt N), Real.sq_sqrt (Nat.cast_nonneg N)]
              ring
      calc Real.sqrt (∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2)
        _ ≤ Real.sqrt ((2 * ε * Real.sqrt N) ^ 2) := Real.sqrt_le_sqrt h_sum_sq
        _ = 2 * ε * Real.sqrt N := Real.sqrt_sq (by positivity)
    have hCS : ∀ u v : Fin N → ℂ, ‖ip u v‖ ≤ norm2 u * norm2 v := fun u v => by
      unfold ip norm2
      calc ‖∑ n, star (u n) * v n‖
        _ ≤ ∑ n, ‖star (u n) * v n‖ := norm_sum_le _ _
        _ = ∑ n, ‖u n‖ * ‖v n‖ := by simp [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ n, ‖u n‖ ^ 2) * Real.sqrt (∑ n, ‖v n‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun n => ‖u n‖) (fun n => ‖v n‖)
    have hip_self : ∀ i : Fin (N ^ 2), ip (atom Φ i) (atom Φ i) = 1 := fun i => by
      have h1 : Real.sqrt (∑ n, ‖atom Φ i n‖ ^ 2) = 1 := hΦ i
      have h2 : ∑ n, ‖atom Φ i n‖ ^ 2 = 1 := by
        have hnonneg : 0 ≤ ∑ n, ‖atom Φ i n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [Real.sq_sqrt hnonneg]
      unfold ip
      have h3 : ∀ n, star (atom Φ i n) * atom Φ i n = ((‖atom Φ i n‖ ^ 2 : ℝ) : ℂ) := fun n => by
        rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      simp_rw [h3]
      rw [← Complex.ofReal_one, ← h2]
      push_cast
      rfl
    have hip_mulVec : ∀ i : Fin (N ^ 2),
        ip (atom Φ i) (Φ.mulVec h) = ∑ j : Fin (N ^ 2), h j * ip (atom Φ i) (atom Φ j) := fun i => by
      unfold ip atom Matrix.mulVec dotProduct
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    have h_coeff_bound : ∀ i : Fin (N ^ 2),
        (1 + coherence Φ) * ‖h i‖ ≤ 2 * ε * Real.sqrt N + coherence Φ * norm1 h := fun i => by
      have h_split : ip (atom Φ i) (Φ.mulVec h) =
          h i + ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by
        rw [hip_mulVec i, ← Finset.add_sum_erase Finset.univ
          (fun j => h j * ip (atom Φ i) (atom Φ j)) (Finset.mem_univ i), hip_self i, mul_one]
      have h_hi_eq : h i = ip (atom Φ i) (Φ.mulVec h) -
          ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by rw [h_split, add_sub_cancel_right]
      have h_erase_bound : ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ ≤
          coherence Φ * (norm1 h - ‖h i‖) := by
        have h_sum_erase : ‖h i‖ + ∑ j ∈ Finset.univ.erase i, ‖h j‖ = norm1 h :=
          Finset.add_sum_erase Finset.univ (fun j => ‖h j‖) (Finset.mem_univ i)
        calc ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j * ip (atom Φ i) (atom Φ j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j‖ * coherence Φ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (hμ_le i j (Ne.symm (Finset.ne_of_mem_erase hj))) (norm_nonneg _)
          _ = (∑ j ∈ Finset.univ.erase i, ‖h j‖) * coherence Φ := (Finset.sum_mul _ _ _).symm
          _ = coherence Φ * (norm1 h - ‖h i‖) := by rw [← h_sum_erase]; ring
      have h_ip_bound : ‖ip (atom Φ i) (Φ.mulVec h)‖ ≤ 2 * ε * Real.sqrt N := by
        calc ‖ip (atom Φ i) (Φ.mulVec h)‖
          _ ≤ norm2 (atom Φ i) * norm2 (Φ.mulVec h) := hCS _ _
          _ = 1 * norm2 (Φ.mulVec h) := by rw [hΦ i]
          _ ≤ 1 * (2 * ε * Real.sqrt N) := mul_le_mul_of_nonneg_left h_res_norm2 zero_le_one
          _ = 2 * ε * Real.sqrt N := one_mul _
      have h_tri : ‖h i‖ ≤ ‖ip (atom Φ i) (Φ.mulVec h)‖ +
          ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ := by
        rw [h_hi_eq]
        exact norm_sub_le _ _
      linarith
    have h_norm1_nonneg : 0 ≤ norm1 h := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h_sum_S_bound : (1 + coherence Φ) * ∑ i ∈ S, ‖h i‖ ≤
        (K : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) := by
      have hS_le : (S.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hS_card
      calc (1 + coherence Φ) * ∑ i ∈ S, ‖h i‖
        _ = ∑ i ∈ S, (1 + coherence Φ) * ‖h i‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ S, (2 * ε * Real.sqrt N + coherence Φ * norm1 h) :=
            Finset.sum_le_sum fun i _ => h_coeff_bound i
        _ = (S.card : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) := by simp [mul_add]
        _ ≤ (K : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) :=
            mul_le_mul_of_nonneg_right hS_le (by positivity)
    have h_main_ineq : (1 + coherence Φ - 2 * (K : ℝ) * coherence Φ) * norm1 h ≤
        4 * (K : ℝ) * ε * Real.sqrt N := by
      have h1 : (1 + coherence Φ) * norm1 h ≤ 2 * ((1 + coherence Φ) * ∑ i ∈ S, ‖h i‖) :=
        calc (1 + coherence Φ) * norm1 h
          _ ≤ (1 + coherence Φ) * (2 * ∑ i ∈ S, ‖h i‖) :=
              mul_le_mul_of_nonneg_left h_cone (by linarith)
          _ = 2 * ((1 + coherence Φ) * ∑ i ∈ S, ‖h i‖) := by ring
      linarith
    have hD_nonneg : 0 ≤ 2 * coherence Φ + 4 * ε * Real.sqrt N / T := by positivity
    have hD_pos : 0 < 2 * coherence Φ + 4 * ε * Real.sqrt N / T := by
      rcases eq_or_lt_of_le hD_nonneg with hD_zero | hD_pos
      · exfalso
        rw [← hD_zero, div_zero] at hK
        have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        linarith
      · exact hD_pos
    have hK_mul : (K : ℝ) * (2 * coherence Φ + 4 * ε * Real.sqrt N / T) < 1 + coherence Φ :=
      (lt_div_iff₀ hD_pos).mp hK
    have hK_div : (4 * (K : ℝ) * ε * Real.sqrt N) / T <
        1 + coherence Φ - 2 * (K : ℝ) * coherence Φ := by
      have h_eq : (K : ℝ) * (2 * coherence Φ + 4 * ε * Real.sqrt N / T) =
          2 * (K : ℝ) * coherence Φ + (4 * (K : ℝ) * ε * Real.sqrt N) / T := by ring
      linarith
    have hK_T : 4 * (K : ℝ) * ε * Real.sqrt N <
        (1 + coherence Φ - 2 * (K : ℝ) * coherence Φ) * T := (div_lt_iff₀ hT).mp hK_div
    have h_rhs_nonneg : 0 ≤ 4 * (K : ℝ) * ε * Real.sqrt N := by positivity
    have h_coeff_pos : 0 < 1 + coherence Φ - 2 * (K : ℝ) * coherence Φ := by
      nlinarith
    nlinarith

end CompressedSensingRadar
