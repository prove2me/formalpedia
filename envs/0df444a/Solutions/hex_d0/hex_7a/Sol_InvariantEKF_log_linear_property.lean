-- Prove2me | solution 1 for InvariantEKF.log_linear_property
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:24:42.853129+00:00
-- url     : https://prove2.me/submissions/cf574fe1-51da-41f6-a06a-5ce22dfc73ef

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem _root_.solution {N d : ℕ} {U : Type*} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L)
    (f : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) (hf : IsGroupAffine G f)
    (u : ℝ → U) (hreg : IsLocLipschitzField (fun t => f (u t)))
    (hcomplete : ∀ a ∈ G, ∃ χ, IsTrajectory G f u (Set.Ici 0) χ ∧ χ 0 = a)
    (A : U → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ t, 0 ≤ t → IsLinearization L (errField left f (u t)) (A (u t)))
    (χ χbar : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hχ : IsTrajectory G f u (Set.Ici 0) χ) (hχbar : IsTrajectory G f u (Set.Ici 0) χbar)
    (ξ : ℝ → Fin d → ℝ) (hξ0 : expG L (ξ 0) = invError left (χ 0) (χbar 0))
    (hξc : ContinuousWithinAt ξ (Set.Ici 0) 0)
    (hξ : ∀ t, 0 < t → HasDerivAt ξ (A (u t) *ᵥ ξ t) t) :
    ∀ t, 0 ≤ t → invError left (χ t) (χbar t) = expG L (ξ t) := by
  have groupExp (z : Fin d → ℝ) : expG L z ∈ G := by
    simpa [expG] using ((hL.2 (L z)).mp ⟨z, rfl⟩ (1 : ℝ))
  have derivation (v : U) (a b) (ha : a ∈ G) (hb : b ∈ G) :
      errField left f v (a*b) = a * errField left f v b + errField left f v a * b := by
    cases left <;> simp [errField, hf v a b ha hb] <;> noncomm_ring
  have bound (t : ℝ) (ht : 0 ≤ t) (z : Fin d → ℝ) :
      ∃ C r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| * ‖z‖ < r → ∀ i j,
        |(errField left f (u t) (expG L (s • z)) -
          s • L (A (u t) *ᵥ z)) i j| ≤ C * (|s| * ‖z‖)^2 := by
    obtain ⟨C,r,hr,h⟩ := hA t ht
    refine ⟨C,r,hr, fun s hs => ?_⟩
    simpa [norm_smul, Real.norm_eq_abs, Matrix.mulVec_smul] using
      h (s • z) (by simpa [norm_smul, Real.norm_eq_abs] using hs)
  have ray (t : ℝ) (ht : 0 ≤ t) (z : Fin d → ℝ) (i j : Fin N) :
      HasDerivAt (fun s : ℝ => errField left f (u t) (expG L (s • z)) i j)
        (L (A (u t) *ᵥ z) i j) 0 := by
    obtain ⟨C,r,hr,h⟩ := bound t ht z
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, |s| * ‖z‖ < r := by
      apply (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      simpa using hr
    have hzero : errField left f (u t) (expG L ((0 : ℝ) • z)) = 0 := by
      cases left <;> simp [expG, errField, NormedSpace.exp_zero]
    rw [hasDerivAt_iff_isLittleO]
    simp only [hzero, Matrix.zero_apply, sub_zero, smul_eq_mul]
    apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_norm_pow_id (E' := ℝ) one_lt_two)
    apply Asymptotics.IsBigO.of_bound (C * ‖z‖^2)
    filter_upwards [hnear] with s hs
    have hb := h s hs i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hb
    simp only [Real.norm_eq_abs, abs_pow, abs_abs]
    convert hb using 1 <;> ring
  letI := Matrix.frobeniusNormedRing (m := Fin N) (α := ℝ)
  letI := Matrix.frobeniusNormedAlgebra (m := Fin N) (R := ℝ) (α := ℝ)
  letI := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  letI := Matrix.frobeniusNormedSpace (R := ℝ) (m := Fin N) (n := Fin N) (α := ℝ)
  let E : (Matrix (Fin N) (Fin N) ℝ) → (Matrix (Fin N) (Fin N) ℝ) := NormedSpace.exp
  have smooth : ContDiff ℝ 2 E := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  let J (X Y : (Matrix (Fin N) (Fin N) ℝ)) (s : ℝ) := s • fderiv ℝ E (s • X) Y
  have jd (X Y : (Matrix (Fin N) (Fin N) ℝ)) (s : ℝ) : HasDerivAt (fun h : ℝ => E (s • (X + h • Y))) (J X Y s) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
    have h2 := h1.const_smul s
    have h3 := ((smooth.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt 0 h2
    have hhfinal := h3
    simp [Function.comp_def, J] at hhfinal ⊢
    exact hhfinal
  have jadd (X Y : (Matrix (Fin N) (Fin N) ℝ)) (s r : ℝ) :
      J X Y (s+r) = J X Y s * E (r • X) + E (s • X) * J X Y r := by
    have he (W : (Matrix (Fin N) (Fin N) ℝ)) : E ((s+r) • W) = E (s • W) * E (r • W) := by
      rw [add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl W).smul_left s).smul_right r)
    apply (jd X Y (s+r)).unique
    simpa only [he, zero_smul, add_zero] using (jd X Y s).fun_mul (jd X Y r)
  have jzero (X Y : (Matrix (Fin N) (Fin N) ℝ)) : HasDerivAt (J X Y) Y 0 := by
    have hJ : DifferentiableAt ℝ (fun s : ℝ => fderiv ℝ E (s • X) Y) 0 := by
      have hd := (smooth.contDiff_fderiv_apply (m := 1) (by decide)).differentiable (by decide)
      exact (hd.comp ((differentiable_id.smul_const X).prodMk (differentiable_const Y))).differentiableAt
    have hzero : fderiv ℝ E 0 = 1 := hasStrictFDerivAt_exp_zero.hasFDerivAt.fderiv
    have hhfinal := (hasDerivAt_id (0 : ℝ)).smul hJ.hasDerivAt
    simp [J, hzero] at hhfinal ⊢
    exact hhfinal
  have exactField (t : ℝ) (ht : 0 ≤ t) (z : Fin d → ℝ) :
      fderiv ℝ E (L z) (L (A (u t) *ᵥ z)) = errField left f (u t) (expG L z) := by
    let X := L z
    let Y := L (A (u t) *ᵥ z)
    let g := errField left f (u t)
    let P (s : ℝ) := E (s • X)
    let D (s : ℝ) := g (P s) - J X Y s
    have hP (s r : ℝ) : P (s+r) = P s * P r := by
      dsimp only [P,E]
      rw [add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right r)
    have hG' (s : ℝ) : P s ∈ G := by simpa [expG,P,X,E] using groupExp (s • z)
    have hadd (s r : ℝ) : D (s+r) = D s * P r + P s * D r := by
      dsimp only [D]
      rw [hP]
      dsimp only [g]
      rw [derivation _ _ _ (hG' s) (hG' r), jadd]
      change P s * g (P r) + g (P s) * P r -
        (J X Y s * P r + P s * J X Y r) = _
      noncomm_ring
    have hz : D 0 = 0 := by cases left <;> simp [D,J,P,g,E,errField,NormedSpace.exp_zero]
    have hd0 : HasDerivAt D 0 0 := by
      have hg : HasDerivAt (fun s => g (P s)) Y 0 := by
        apply hasDerivAt_pi.mpr
        intro i
        apply hasDerivAt_pi.mpr
        intro j
        simpa [expG,E,P,g,X,Y] using ray t ht z i j
      have hhfinal := hg.sub (jzero X Y)
      simp [D] at hhfinal ⊢
      exact hhfinal
    have hd (s : ℝ) : HasDerivAt D (D s * X) s := by
      have hp0 : HasDerivAt P X (s-s) := by
        have hhfinal := hasDerivAt_exp_smul_const X (0 : ℝ)
        simp [P,E,NormedSpace.exp_zero] at hhfinal ⊢
        exact hhfinal
      have h0 : HasDerivAt D 0 (s-s) := by simpa using hd0
      have hh := ((hp0.comp_sub_const s s).const_mul (D s)).add
        ((h0.comp_sub_const s s).const_mul (P s))
      have he (r : ℝ) : D r = D s * P (r-s) + P s * D (r-s) := by
        simpa using hadd s (r-s)
      have hh' : HasDerivAt (fun r => D s * P (r-s) + P s * D (r-s)) (D s * X) s := by
        simp at hh
        exact hh
      exact hh'.congr_of_eventuallyEq (Filter.Eventually.of_forall he)
    let Q (s : ℝ) := D s * P (-s)
    have hQ (s : ℝ) : HasDerivAt Q 0 s := by
      have hp := (hasDerivAt_exp_smul_const' X (-s)).scomp s (hasDerivAt_id s).neg
      have hp' : HasDerivAt (fun r => P (-r)) (-(X * P (-s))) s := by
        simp [P,E,Function.comp_def] at hp ⊢
        exact hp
      have hprod := (hd s).fun_mul hp'
      simp [Q,mul_assoc] at hprod ⊢
      exact hprod
    have he := is_const_of_deriv_eq_zero (fun s => (hQ s).differentiableAt)
      (fun s => (hQ s).deriv) 1 0
    have hundo := congrArg (fun a : (Matrix (Fin N) (Fin N) ℝ) => a * P 1) he
    change D 1 * P (-1) * P 1 = D 0 * P (-0) * P 1 at hundo
    rw [mul_assoc, ← hP, neg_add_cancel, hz, zero_mul, zero_mul] at hundo
    have hd1 : D 1 = 0 := by simpa [P,E,NormedSpace.exp_zero] using hundo
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa [D,P,E,J,X,Y,expG,g] using hd1
  let η (s : ℝ) := expG L (ξ s)
  have hη (t : ℝ) (ht : 0 < t) : HasDerivAt η (errField left f (u t) (η t)) t := by
    have hlin := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hξ t ht)
    rw [show η t = expG L (ξ t) from rfl, ← exactField t ht.le (ξ t)]
    exact ((smooth.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t hlin
  let P (s : ℝ) := if left then χ s * η s else η s * χ s
  have dχ (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt χ (f (u s) (χ s)) (Set.Ici 0) s :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hχ.2 s hs i)
  have db (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt χbar (f (u s) (χbar s)) (Set.Ici 0) s :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hχbar.2 s hs i)
  have dP (s : ℝ) (hs : 0 < s) : HasDerivAt P (f (u s) (P s)) s := by
    have dc := (dχ s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have de := hη s hs
    have hg := groupExp (ξ s)
    change η s ∈ G at hg
    have hg' := hχ.1 s hs.le
    cases left
    · change HasDerivAt (fun r => η r * χ r) (f (u s) (η s * χ s)) s
      rw [hf _ _ _ hg hg']
      have hprod := de.fun_mul dc
      apply HasDerivAt.congr_deriv hprod
      dsimp [errField]
      noncomm_ring
    · change HasDerivAt (fun r => χ r * η r) (f (u s) (χ s * η s)) s
      rw [hf _ _ _ hg' hg]
      have hprod := dc.fun_mul de
      apply HasDerivAt.congr_deriv hprod
      dsimp [errField]
      noncomm_ring
  have hP0 : P 0 = χbar 0 := by
    have hu := (hG.2.1 _ (hχ.1 0 (show (0:ℝ) ≤ 0 from le_rfl))).1
    cases left
    · simp [P,η,hξ0,invError,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu]
    · simp [P,η,hξ0,invError,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu]
  have cP : ContinuousOn P (Set.Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with h|h
    · subst s
      have ce : ContinuousWithinAt η (Set.Ici 0) 0 :=
        smooth.continuous.continuousAt.comp_continuousWithinAt
          (L.toContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt hξc)
      cases left
      · exact ce.mul (dχ 0 le_rfl).continuousWithinAt
      · exact (dχ 0 le_rfl).continuousWithinAt.mul ce
    · exact (dP s h).continuousAt.continuousWithinAt
  have cb : ContinuousOn χbar (Set.Ici 0) := fun s hs => (db s hs).continuousWithinAt
  have hn (X : (Matrix (Fin N) (Fin N) ℝ)) : ‖X‖ = frob X := by
    simp [Matrix.frobenius_norm_def, frob, Real.sqrt_eq_rpow, sq_abs]
  intro T hT
  let S : Set ℝ := {s | χbar (max 0 s) = P (max 0 s)}
  have hcl : IsClosed S := isClosed_eq
    (cb.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
    (cP.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
  have hST : T ∈ S := by
    apply (hcl.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (by simpa [S] using hP0.symm) hT
    intro x hx
    have hx0 := hx.2.1
    have he : χbar x = P x := by simpa [S, max_eq_right hx0] using hx.1
    obtain ⟨r, hr, K, hK⟩ := hreg T (χbar x)
    let B := Metric.ball (χbar x) r
    have hnear : {s | χbar s ∈ B ∧ P s ∈ B} ∈ 𝓝[≥] x := by
      apply Filter.inter_mem
      · exact ((cb x hx0).mono (Set.Ici_subset_Ici.mpr hx0)) (Metric.ball_mem_nhds _ hr)
      · exact ((cP x hx0).mono (Set.Ici_subset_Ici.mpr hx0)) (by rw [← he]; exact Metric.ball_mem_nhds _ hr)
    obtain ⟨b, hb, hB⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hnear
    let y := min b T
    have hy : x < y := lt_min hb hx.2.2
    let W := fun s => χbar s - P s
    have wc : ContinuousOn W (Set.Ici 0) := cb.sub cP
    have boundAt (a : ℝ) (ha : x < a) (hay : a < y) :
        ‖W y‖ ≤ ‖W a‖ * Real.exp (K * (y-a)) := by
      have hh := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := W) (f' := fun s => f (u s) (χbar s) - f (u s) (P s))
        (a := a) (b := y) (K := K) (ε := 0) (δ := ‖W a‖)
        (wc.mono (fun s hs => hx0.trans (ha.le.trans hs.1))) (by
          intro s hs
          have hs0 := lt_of_le_of_lt hx0 (ha.trans_le hs.1)
          exact ((db s hs0.le).hasDerivAt (Ici_mem_nhds hs0) |>.sub (dP s hs0)).hasDerivWithinAt)
        le_rfl (by
          intro s hs
          obtain ⟨h1,h2⟩ := hB (show s ∈ Set.Icc x b from
            ⟨ha.le.trans hs.1,hs.2.le.trans (min_le_left _ _)⟩)
          simp only [B,Metric.mem_ball,dist_eq_norm,hn] at h1 h2
          simpa [W,hn] using hK s ⟨hx0.trans (ha.le.trans hs.1),hs.2.le.trans (min_le_right _ _)⟩
            _ _ h1 h2) y ⟨hay.le,le_rfl⟩
      simpa [gronwallBound_ε0] using hh
    have hc := ((wc x hx0).mono (show Set.Ioi x ⊆ Set.Ici 0 from fun a ha => hx0.trans ha.le)).norm
    have hex : Continuous (fun a : ℝ => Real.exp (K * (y-a))) := by fun_prop
    have hlim := hc.mul hex.continuousAt.continuousWithinAt
    have wy : W y = 0 := by
      apply norm_le_zero_iff.mp
      have hh : ‖W y‖ ≤ ‖W x‖ * Real.exp (K*(y-x)) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with a ha hb
          exact boundAt a ha hb)
      simpa [W, he] using hh
    exact ⟨y, by simpa [S,max_eq_right (hx0.trans hy.le)] using sub_eq_zero.mp wy,hy,min_le_right _ _⟩
  have he : χbar T = P T := by simpa [S,max_eq_right hT] using hST
  have hu := (hG.2.1 _ (hχ.1 T hT)).1
  rw [he]
  cases left
  · simp [P,invError,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,η]
  · simp [P,invError,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,η]

end InvariantEKF
