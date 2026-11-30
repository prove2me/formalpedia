-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:34.620264+00:00
-- url     : https://prove2.me/submissions/e520cab6-566c-4d54-864d-f442112cd2ac

import Mathlib
import Definitions.hex_8d.hex_67.Def_PDSmooth_Framework_Setting
import Definitions.hex_24.hex_2f.Def_PDSmooth_Framework_Supplement_Alg3

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

open MeasureTheory ProbabilityTheory PDSmooth.Framework

/-- Theorem 7.1, p. 33, corrected: the page states `λ ∈ (0, γ⁻¹)`, but the statement is false for
`γλ > 5/6` (see the Formalization Note of the item); it is stated for `0 < λ ≤ (2γ)⁻¹`, the range on
which the proof's (I.2) is valid. Fix `ε > 0`. For a run of Algorithm 3 from `x₁ ∈ X` with
`η = ε²λ/(12β²_X)`, `K` iterations, `K ≥ 8β²_XΔ_q(x₁)/(λε²)` where `Δ_q(x₁) ≥ q(x₁) − q*`, and output
`x_out = x_κ` with `κ ∼ Unif{1,…,K}` independent of the iterates, `‖x_out − prox(q, x_out, λ)‖` is
integrable and `E[‖x_out − prox(q, x_out, λ)‖] ≤ ελ/β_X`. -/
theorem solution {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ} {g : F → ℝ} {r : E → ℝ} {ωX : E → ℝ} {ωY : F → ℝ}
    {γ βX : ℝ} (hA : StandingAssumptions X Y Φ g r ωX ωY γ βX)
    (ε lam η Δq : ℝ) (K : ℕ) (x1 : E) (x : ℕ → Ω → E) (κ : Ω → ℕ) (p : E → E)
    (hε : 0 < ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ (2 * γ)⁻¹)
    (hΔ : ∀ z ∈ X, qObj Φ g r Y x1 - qObj Φ g r Y z ≤ Δq)
    (hη : η = ε ^ 2 * lam / (12 * βX ^ 2))
    (hK1 : 1 ≤ K) (hK : 8 * βX ^ 2 * Δq / (lam * ε ^ 2) ≤ (K : ℝ))
    (hrun : IsAlg3Run P X Y Φ g r ωX ωY lam η K x1 x)
    (hκ : IsUniformIndex P κ K) (hind : IndepFun κ (fun ω k => x k ω) P)
    (hp : ∀ z ∈ X, IsProx (qObj Φ g r Y) ωX X lam z (p z)) :
    Integrable (fun ω => ‖x (κ ω) ω - p (x (κ ω) ω)‖) P ∧
      ∫ ω, ‖x (κ ω) ω - p (x (κ ω) ω)‖ ∂P ≤ ε * lam / βX := by
        obtain ⟨hx1X, hx1, hxm, hstep⟩ := hrun
        obtain ⟨hκm, hκu⟩ := hκ
        have hγ := hA.γ_pos
        have hβ : 0 < βX := lt_of_lt_of_le one_pos hA.βX_ge
        have hη0 : 0 < η := by rw [hη]; positivity
        have hγl : γ * lam ≤ 1 / 2 := by
          have h1 : γ * lam ≤ γ * (2 * γ)⁻¹ := mul_le_mul_of_nonneg_left hlam1 hγ.le
          have h2 : γ * (2 * γ)⁻¹ = 1 / 2 := by field_simp
          linarith
        have hσ : lam⁻¹ / 2 ≤ lam⁻¹ - γ := by
          have h1 : γ = (γ * lam) * lam⁻¹ := by field_simp
          have h2 : (γ * lam) * lam⁻¹ ≤ 1 / 2 * lam⁻¹ :=
            mul_le_mul_of_nonneg_right hγl (inv_pos.mpr hlam0).le
          linarith
        have hli : 0 < lam⁻¹ := inv_pos.mpr hlam0
        set ρ : ℝ := η / (4 * rangeY ωY Y) with hρdef
        have : Nonempty Y := hA.Y_nonempty.to_subtype
        -- bounded above facts
        have bddOf : ∀ h : F → ℝ, ContinuousOn h Y → BddAbove (Set.range (fun y : Y => h y)) := by
          intro h hh
          have := (hA.Y_compact.image_of_continuousOn hh).bddAbove
          rwa [Set.image_eq_range] at this
        have hR0 : 0 ≤ rangeY ωY Y := Real.iSup_nonneg (fun y => abs_nonneg _)
        have hωYle : ∀ y ∈ Y, |ωY y| ≤ rangeY ωY Y := fun y hy =>
          le_ciSup (bddOf (fun y => |ωY y|) hA.ωY_cont.abs) ⟨y, hy⟩
        have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
        have hρR : ρ * rangeY ωY Y ≤ η / 4 := by
          rcases hR0.eq_or_lt with h | h
          · rw [← h]; simp; positivity
          · rw [hρdef]; apply le_of_eq; field_simp
        have hΦy : ∀ z ∈ X, ContinuousOn (fun y => Φ z y) Y := by
          intro z hz
          have : ContinuousOn ((fun p : E × F => Φ p.1 p.2) ∘ (fun y : F => (z, y))) Y :=
            hA.Φ_cont.comp (by fun_prop) (fun y hy => ⟨hz, hy⟩)
          exact this
        have hfc : ∀ z ∈ X, ContinuousOn (fun y => Φ z y - g y) Y := fun z hz => (hΦy z hz).sub hA.g_cont
        have hfsc : ∀ z ∈ X, ContinuousOn (fun y => Φ z y - g y - ρ * ωY y) Y := fun z hz =>
          (hfc z hz).sub (continuousOn_const.mul hA.ωY_cont)
        have hfle : ∀ z ∈ X, ∀ y ∈ Y, Φ z y - g y ≤ fMax Φ g Y z := fun z hz y hy =>
          le_ciSup (bddOf _ (hfc z hz)) ⟨y, hy⟩
        have hfsle : ∀ z ∈ X, ∀ y ∈ Y, Φ z y - g y - ρ * ωY y ≤ fSmooth Φ g ωY Y ρ z := fun z hz y hy =>
          le_ciSup (bddOf _ (hfsc z hz)) ⟨y, hy⟩
        have hρω : ∀ y ∈ Y, |ρ * ωY y| ≤ η / 4 := by
          intro y hy
          rw [abs_mul, abs_of_nonneg hρ0]
          exact (mul_le_mul_of_nonneg_left (hωYle y hy) hρ0).trans hρR
        have hq1 : ∀ z ∈ X, qSmooth Φ g r ωY Y ρ z ≤ qObj Φ g r Y z + η / 4 := by
          intro z hz
          have : fSmooth Φ g ωY Y ρ z ≤ fMax Φ g Y z + η / 4 := by
            apply ciSup_le
            rintro ⟨y, hy⟩
            have h1 := hfle z hz y hy
            have h2 := abs_le.mp (hρω y hy)
            simp only
            linarith [h2.1]
          unfold qSmooth qObj
          linarith
        have hq2 : ∀ z ∈ X, qObj Φ g r Y z ≤ qSmooth Φ g r ωY Y ρ z + η / 4 := by
          intro z hz
          have : fMax Φ g Y z ≤ fSmooth Φ g ωY Y ρ z + η / 4 := by
            apply ciSup_le
            rintro ⟨y, hy⟩
            have h1 := hfsle z hz y hy
            have h2 := abs_le.mp (hρω y hy)
            simp only
            linarith [h2.2]
          unfold qSmooth qObj
          linarith
        -- strong convexity of ωX
        have hωsc : ∀ u ∈ X, ∀ v ∈ X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            ωX ((1 - t) • u + t • v) ≤ (1 - t) * ωX u + t * ωX v
              - (1 - t) * t * (1 / 2 * ‖u - v‖ ^ 2) := by
          intro u hu v hv t ht0 ht1
          have := hA.ωX_strong.2 hu hv (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
          simpa [smul_eq_mul] using this
        -- Bregman nonneg
        have hbreg : ∀ z ∈ X, ∀ u ∈ X, 0 ≤ bregman ωX u z := by
          intro z hz u hu
          unfold bregman
          have hd : HasDerivAt (fun t : ℝ => ωX (z + t • (u - z))) (fderiv ℝ ωX z (u - z)) 0 := by
            have h1 : HasFDerivAt ωX (fderiv ℝ ωX z) (z + (0:ℝ) • (u - z)) := by
              simpa using (hA.ωX_diff z hz).hasFDerivAt
            have h2 : HasDerivAt (fun t : ℝ => z + t • (u - z)) (u - z) 0 := by
              simpa using ((hasDerivAt_id (0:ℝ)).smul_const (u - z)).const_add z
            exact h1.comp_hasDerivAt (0:ℝ) h2
          have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
            (nhdsWithin_mono (0:ℝ) (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => (ne_of_gt ht : t ≠ 0)))
          have : fderiv ℝ ωX z (u - z) ≤ ωX u - ωX z := by
            apply le_of_tendsto hs
            have : Set.Ioc (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT one_pos
            filter_upwards [this] with t ht
            rw [slope_def_field]
            simp only [zero_smul, add_zero, sub_zero]
            rw [div_le_iff₀ ht.1]
            have h := hωsc z hz u hu t ht.1.le ht.2
            have e : z + t • (u - z) = (1 - t) • z + t • u := by module
            rw [e]
            have : 0 ≤ (1 - t) * t * (1 / 2 * ‖z - u‖ ^ 2) := by
              have := ht.1.le
              have : 0 ≤ 1 - t := by linarith [ht.2]
              positivity
            linarith
          linarith
        -- weak convexity of fMax
        have hfwc : ∀ u ∈ X, ∀ v ∈ X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            fMax Φ g Y ((1 - t) • u + t • v) ≤ (1 - t) * fMax Φ g Y u + t * fMax Φ g Y v
              + (1 - t) * t * (γ / 2 * ‖u - v‖ ^ 2) := by
          intro u hu v hv t ht0 ht1
          have hw : (1 - t) • u + t • v ∈ X := hA.X_convex hu hv (by linarith) ht0 (by ring)
          set w := (1 - t) • u + t • v with hwdef
          apply ciSup_le
          rintro ⟨y, hy⟩
          simp only
          have e1 : u - w = t • (u - v) := by rw [hwdef]; module
          have e2 : v - w = (-(1 - t)) • (u - v) := by rw [hwdef]; module
          have h1 := hA.weakConvex y hy w hw u hu
          have h2 := hA.weakConvex y hy w hw v hv
          rw [e1, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul] at h1
          rw [e2, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul] at h2
          have h3 := hfle u hu y hy
          have h4 := hfle v hv y hy
          have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - t)
          have h2' := mul_le_mul_of_nonneg_left h2 ht0
          have h3' := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 - t)
          have h4' := mul_le_mul_of_nonneg_left h4 ht0
          linarith
        -- growth at the minimizer
        have hgrow : ∀ z ∈ X, ∀ u ∈ X, Qprox (qObj Φ g r Y) ωX lam z (p z) + lam⁻¹ / 4 * ‖u - p z‖ ^ 2
            ≤ Qprox (qObj Φ g r Y) ωX lam z u := by
          intro z hz u hu
          obtain ⟨hpX, hpmin⟩ := hp z hz
          have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
              Qprox (qObj Φ g r Y) ωX lam z (p z) + (1 - t) * (lam⁻¹ / 4 * ‖u - p z‖ ^ 2)
                ≤ Qprox (qObj Φ g r Y) ωX lam z u := by
            intro t ht0 ht1
            have hw : (1 - t) • p z + t • u ∈ X := hA.X_convex hpX hu (by linarith) ht0.le (by ring)
            have hm := hpmin _ hw
            have a1 := hfwc _ hpX _ hu t ht0.le ht1
            have a2 := hωsc _ hpX _ hu t ht0.le ht1
            have a3 := hA.r_convex.2 hpX hu (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
            simp only [smul_eq_mul] at a3
            have a4 : fderiv ℝ ωX z ((1 - t) • p z + t • u - z)
                = (1 - t) * fderiv ℝ ωX z (p z - z) + t * fderiv ℝ ωX z (u - z) := by
              have : (1 - t) • p z + t • u - z = (1 - t) • (p z - z) + t • (u - z) := by module
              rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have a2' := mul_le_mul_of_nonneg_left a2 hli.le
            rw [norm_sub_rev (p z) u] at a1 a2'
            have hN : 0 ≤ ‖u - p z‖ ^ 2 := by positivity
            have a5 : (1 - t) * t * (lam⁻¹ / 4 * ‖u - p z‖ ^ 2)
                ≤ (1 - t) * t * ((lam⁻¹ - γ) / 2 * ‖u - p z‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) ht0.le)
              apply mul_le_mul_of_nonneg_right _ hN
              linarith
            unfold Qprox bregman qObj at hm ⊢
            rw [a4] at hm
            have h6 : t * ((fMax Φ g Y (p z) + r (p z) + lam⁻¹ * (ωX (p z) - ωX z - fderiv ℝ ωX z (p z - z)))
                + (1 - t) * (lam⁻¹ / 4 * ‖u - p z‖ ^ 2)) ≤
                t * (fMax Φ g Y u + r u + lam⁻¹ * (ωX u - ωX z - fderiv ℝ ωX z (u - z))) := by
              generalize fderiv ℝ ωX z (p z - z) = A at *
              generalize fderiv ℝ ωX z (u - z) = B at *
              generalize ‖u - p z‖ ^ 2 = N at *
              linarith
            exact le_of_mul_le_mul_left h6 ht0
          by_contra hcon
          push Not at hcon
          have hlim : Filter.Tendsto (fun t : ℝ => Qprox (qObj Φ g r Y) ωX lam z (p z)
              + (1 - t) * (lam⁻¹ / 4 * ‖u - p z‖ ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (Qprox (qObj Φ g r Y) ωX lam z (p z) + (1 - 0) * (lam⁻¹ / 4 * ‖u - p z‖ ^ 2))) := by
            apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
            apply Continuous.tendsto
            fun_prop
          have hle := le_of_tendsto hlim (b := Qprox (qObj Φ g r Y) ωX lam z u) (by
            filter_upwards [Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht
            exact key t ht.1 ht.2)
          simp only [sub_zero, one_mul] at hle
          linarith
        -- Lipschitz
        have hplip : ∀ z ∈ X, ∀ z' ∈ X, ‖p z - p z'‖ ≤ 2 * βX * ‖z - z'‖ := by
          intro z hz z' hz'
          have g1 := hgrow z hz (p z') (hp z' hz').1
          have g2 := hgrow z' hz' (p z) (hp z hz).1
          rw [norm_sub_rev (p z') (p z)] at g1
          unfold Qprox bregman at g1 g2
          have e : fderiv ℝ ωX z (p z - z) - fderiv ℝ ωX z (p z' - z)
              - (fderiv ℝ ωX z' (p z - z') - fderiv ℝ ωX z' (p z' - z'))
              = (fderiv ℝ ωX z - fderiv ℝ ωX z') (p z - p z') := by
            rw [← map_sub, ← map_sub, sub_apply]
            congr 2 <;> abel
          have b : (fderiv ℝ ωX z - fderiv ℝ ωX z') (p z - p z') ≤ βX * ‖z - z'‖ * ‖p z - p z'‖ :=
            (le_abs_self _).trans (((fderiv ℝ ωX z - fderiv ℝ ωX z').le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hA.ωX_lip z hz z' hz') (norm_nonneg _)))
          rw [← e] at b
          have b' := mul_le_mul_of_nonneg_left b hli.le
          have h7 : lam⁻¹ * (‖p z - p z'‖ * ‖p z - p z'‖) ≤ lam⁻¹ * ((2 * βX * ‖z - z'‖) * ‖p z - p z'‖) := by
            linarith
          have h8 := le_of_mul_le_mul_left h7 hli
          rcases (norm_nonneg (p z - p z')).eq_or_lt with h | h
          · rw [← h]; positivity
          · exact le_of_mul_le_mul_right h8 h
        have hpcont : ContinuousOn p X := by
          have : LipschitzOnWith (Real.toNNReal (2 * βX)) p X := by
            apply LipschitzOnWith.of_dist_le_mul
            intro z hz z' hz'
            rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
            exact hplip z hz z' hz'
          exact this.continuousOn
        have hXm : MeasurableSet X := hA.X_closed.measurableSet
        obtain ⟨φ, hφm, hφ⟩ : ∃ φ : E → ℝ, Measurable φ ∧ ∀ z ∈ X, φ z = ‖z - p z‖ := by
          classical
          refine ⟨X.piecewise (fun z => ‖z - p z‖) (fun _ => 0), ?_, ?_⟩
          · exact ContinuousOn.measurable_piecewise (continuousOn_id.sub hpcont).norm
              continuousOn_const hXm
          · intro z hz; simp [hz]
        have hxX : ∀ k, 1 ≤ k → k ≤ K + 1 → ∀ ω, x k ω ∈ X := by
          intro k hk1 hk2 ω
          rcases hk1.eq_or_lt with h | h
          · rw [← h, hx1]; exact hx1X
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            exact (hstep j (by omega) (by omega)).1 ω
        -- the process Z
        obtain ⟨Z, hZ0, hZ⟩ : ∃ Z : ℕ → Ω → ℝ, (Z 0 = fun _ => qObj Φ g r Y x1 - η / 4) ∧
            ∀ k, 1 ≤ k → Z k = fun ω => Qprox (qSmooth Φ g r ωY Y ρ) ωX lam (x k ω) (x (k + 1) ω) := by
          refine ⟨fun k => if k = 0 then (fun _ => qObj Φ g r Y x1 - η / 4) else
            fun ω => Qprox (qSmooth Φ g r ωY Y ρ) ωX lam (x k ω) (x (k + 1) ω), by simp, ?_⟩
          intro k hk
          simp [show k ≠ 0 by omega]
        have hZint : ∀ k, k ≤ K → Integrable (Z k) P := by
          intro k hk
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [h, hZ0]; exact integrable_const _
          · rw [hZ k h]; exact (hstep k h hk).2.1
        -- Z (k) dominates q(x_{k+1}) - η/4
        have hZq : ∀ k, k ≤ K → ∀ ω, qObj Φ g r Y (x (k + 1) ω) ≤ Z k ω + η / 4 := by
          intro k hk ω
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; rw [hZ0, zero_add, hx1]; simp
          · rw [hZ k h]
            have h1 := hq2 _ (hxX (k + 1) (by omega) (by omega) ω)
            have h2 := hbreg _ (hxX k h (by omega) ω) _ (hxX (k + 1) (by omega) (by omega) ω)
            have h3 := mul_nonneg hli.le h2
            simp only [Qprox]
            linarith
        have hself : ∀ z, Qprox (qObj Φ g r Y) ωX lam z z = qObj Φ g r Y z := by
          intro z; simp [Qprox, bregman]
        have hQlow : ∀ z ∈ X, qObj Φ g r Y x1 - Δq ≤ Qprox (qObj Φ g r Y) ωX lam z (p z) := by
          intro z hz
          have h1 := hΔ _ (hp z hz).1
          have h3 := mul_nonneg hli.le (hbreg z hz _ (hp z hz).1)
          simp only [Qprox]
          linarith
        have hZlow : ∀ k, k ≤ K → ∀ ω, qObj Φ g r Y x1 - Δq - η / 4 ≤ Z k ω := by
          intro k hk ω
          have h1 := hZq k hk ω
          have h2 := hΔ _ (hxX (k + 1) (by omega) (by omega) ω)
          linarith
        have hd : ∀ k, k < K → ∀ ω, Qprox (qObj Φ g r Y) ωX lam (x (k + 1) ω) (p (x (k + 1) ω))
            + lam⁻¹ / 4 * (φ (x (k + 1) ω)) ^ 2 ≤ Z k ω + η / 4 := by
          intro k hk ω
          have hX := hxX (k + 1) (by omega) (by omega) ω
          have h1 := hgrow _ hX _ hX
          rw [hself, ← hφ _ hX] at h1
          exact h1.trans (hZq k hk.le ω)
        have hφx : ∀ k, 1 ≤ k → k ≤ K → Measurable (fun ω => φ (x k ω)) := fun k h1 h2 =>
          hφm.comp (hxm k h1 (by omega))
        have hd2int : ∀ k, k < K → Integrable (fun ω => (φ (x (k + 1) ω)) ^ 2) P := by
          intro k hk
          have hb : Integrable (fun ω => 4 * lam * (Z k ω + η / 4 - (qObj Φ g r Y x1 - Δq))) P :=
            (((hZint k hk.le).add (integrable_const _)).sub (integrable_const _)).const_mul _
          refine hb.mono' ((hφx (k + 1) (by omega) (by omega)).pow_const 2).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall (fun ω => ?_)
          have h1 := hd k hk ω
          have h2 := hQlow _ (hxX (k + 1) (by omega) (by omega) ω)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h3 : lam⁻¹ / 4 * (φ (x (k + 1) ω)) ^ 2 ≤ Z k ω + η / 4 - (qObj Φ g r Y x1 - Δq) := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * lam)
          have h5 : 4 * lam * (lam⁻¹ / 4 * (φ (x (k + 1) ω)) ^ 2) = (φ (x (k + 1) ω)) ^ 2 := by
            field_simp
          linarith
        have hrec : ∀ k, k < K → ∫ ω, Z (k + 1) ω ∂P + lam⁻¹ / 4 * ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P
            ≤ ∫ ω, Z k ω ∂P + 3 / 2 * η := by
          intro k hk
          obtain ⟨-, hint, hce⟩ := hstep (k + 1) (by omega) (by omega)
          have hm : MeasurableSpace.comap (x (k + 1)) ‹MeasurableSpace E› ≤ ‹MeasurableSpace Ω› :=
            (hxm (k + 1) (by omega) (by omega)).comap_le
          rw [← hZ (k + 1) (by omega)] at hint hce
          have hmono : ∫ ω, (P[Z (k + 1) | MeasurableSpace.comap (x (k + 1)) ‹MeasurableSpace E›]) ω ∂P
              ≤ ∫ ω, (Z k ω + 3 / 2 * η - lam⁻¹ / 4 * (φ (x (k + 1) ω)) ^ 2) ∂P := by
            apply integral_mono_ae integrable_condExp
            · exact ((hZint k hk.le).add (integrable_const _)).sub ((hd2int k hk).const_mul _)
            · filter_upwards [hce] with ω hω
              have hX := hxX (k + 1) (by omega) (by omega) ω
              have hpX := (hp _ hX).1
              have h1 := hω _ hpX
              have h2 := hq1 _ hpX
              have h3 := hd k hk ω
              simp only [Qprox] at h1 h3
              linarith
          rw [integral_condExp hm] at hmono
          have hi1 : Integrable (fun ω => Z k ω + 3 / 2 * η) P := (hZint k hk.le).add (integrable_const _)
          have hi2 : Integrable (fun ω => lam⁻¹ / 4 * (φ (x (k + 1) ω)) ^ 2) P := (hd2int k hk).const_mul _
          rw [integral_sub hi1 hi2, integral_add (hZint k hk.le) (integrable_const _),
            integral_const_mul (lam⁻¹ / 4), integral_const, probReal_univ, one_smul] at hmono
          linarith
        have htel : ∀ n, n ≤ K → ∫ ω, Z n ω ∂P
            + lam⁻¹ / 4 * ∑ k ∈ Finset.range n, ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P
            ≤ qObj Φ g r Y x1 - η / 4 + n * (3 / 2 * η) := by
          intro n
          induction n with
          | zero => intro _; simp [hZ0]
          | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 := hrec n (by omega)
            rw [Finset.sum_range_succ]
            push_cast
            linarith
        have hZKlow : qObj Φ g r Y x1 - Δq - η / 4 ≤ ∫ ω, Z K ω ∂P := by
          have := integral_mono (μ := P) (integrable_const (qObj Φ g r Y x1 - Δq - η / 4)) (hZint K le_rfl)
            (fun ω => hZlow K le_rfl ω)
          simpa using this
        have hKpos : (0:ℝ) < K := by exact_mod_cast hK1
        set a : ℝ := ε * lam / βX with hadef
        have ha : 0 < a := by positivity
        have hsum : ∑ k ∈ Finset.range K, ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P ≤ K * a ^ 2 := by
          have h1 := htel K le_rfl
          have h2 : lam⁻¹ / 4 * ∑ k ∈ Finset.range K, ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P
              ≤ Δq + K * (3 / 2 * η) := by linarith
          have h3 : Δq ≤ K * (lam * ε ^ 2) / (8 * βX ^ 2) := by
            rw [div_le_iff₀ (by positivity)] at hK
            rw [le_div_iff₀ (by positivity)]
            linarith
          have h4 : Δq + K * (3 / 2 * η) ≤ lam⁻¹ / 4 * (K * a ^ 2) := by
            have : K * (lam * ε ^ 2) / (8 * βX ^ 2) + K * (3 / 2 * η) = lam⁻¹ / 4 * (K * a ^ 2) := by
              rw [hη, hadef]; field_simp; ring
            linarith
          exact le_of_mul_le_mul_left (h2.trans h4) (by positivity)
        -- E d ≤ a/2 + E d² / (2a)
        have hamgm : ∀ s : ℝ, s ≤ a / 2 + (2 * a)⁻¹ * s ^ 2 := by
          intro s
          have : a / 2 + (2 * a)⁻¹ * s ^ 2 - s = (2 * a)⁻¹ * (a - s) ^ 2 := by field_simp; ring
          have h2 : 0 ≤ (2 * a)⁻¹ * (a - s) ^ 2 := by positivity
          linarith
        have hφnn : ∀ k, k < K → ∀ ω, 0 ≤ φ (x (k + 1) ω) := by
          intro k hk ω
          rw [hφ _ (hxX (k + 1) (by omega) (by omega) ω)]
          exact norm_nonneg _
        have hdint : ∀ k, k < K → Integrable (fun ω => φ (x (k + 1) ω)) P := by
          intro k hk
          have hb : Integrable (fun ω => a / 2 + (2 * a)⁻¹ * (φ (x (k + 1) ω)) ^ 2) P :=
            (integrable_const _).add ((hd2int k hk).const_mul _)
          refine hb.mono' (hφx (k + 1) (by omega) (by omega)).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall (fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hφnn k hk ω)]
          exact hamgm _
        have hEd : ∀ k, k < K → ∫ ω, φ (x (k + 1) ω) ∂P
            ≤ a / 2 + (2 * a)⁻¹ * ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P := by
          intro k hk
          have := integral_mono (μ := P) (hdint k hk)
            ((integrable_const (a / 2)).add ((hd2int k hk).const_mul (2 * a)⁻¹)) (fun ω => hamgm _)
          simp only [Pi.add_apply] at this
          rw [integral_add (integrable_const _) ((hd2int k hk).const_mul _), integral_const_mul] at this
          simpa using this
        -- κ lives in {1..K} a.s.
        have hKenn : (K : ENNReal) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
        have hκae : ∀ᵐ ω ∂P, κ ω ∈ Finset.Icc 1 K := by
          have hs : MeasurableSet (κ ⁻¹' (Finset.Icc 1 K : Finset ℕ)) := hκm (Finset.measurableSet _)
          have h1 : P (κ ⁻¹' (Finset.Icc 1 K : Finset ℕ)) = 1 := by
            rw [← sum_measure_preimage_singleton (Finset.Icc 1 K)
              (fun y _ => hκm (measurableSet_singleton y)), Finset.sum_congr rfl hκu]
            simp [ENNReal.mul_inv_cancel hKenn (ENNReal.natCast_ne_top K)]
          have h2 := (prob_compl_eq_zero_iff hs).mpr h1
          rw [ae_iff]
          exact h2
        -- decomposition
        have hdec : (fun ω => ‖x (κ ω) ω - p (x (κ ω) ω)‖) =ᵐ[P]
            (fun ω => ∑ k ∈ Finset.range K, (({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω))
              * φ (x (k + 1) ω)) := by
          filter_upwards [hκae] with ω hω
          rw [Finset.mem_Icc] at hω
          rw [Finset.sum_eq_single (κ ω - 1)]
          · have e : κ ω - 1 + 1 = κ ω := by omega
            rw [e, hφ _ (hxX (κ ω) hω.1 (by omega) ω)]
            simp
          · intro b _ hb
            have : κ ω ≠ b + 1 := by omega
            simp [this]
          · intro h
            exact absurd (Finset.mem_range.mpr (by omega)) h
        have hindm : Measurable (({1} : Set ℕ).indicator (fun _ => (1:ℝ))) := measurable_from_top
        have hterm : ∀ k, k < K →
            Integrable (fun ω => (({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω)) * φ (x (k + 1) ω)) P ∧
            ∫ ω, (({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω)) * φ (x (k + 1) ω) ∂P
              = (K : ℝ)⁻¹ * ∫ ω, φ (x (k + 1) ω) ∂P := by
          intro k hk
          have hI : IndepFun (fun ω => ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω))
              (fun ω => φ (x (k + 1) ω)) P :=
            hind.comp (φ := ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)))
              (ψ := fun f : ℕ → E => φ (f (k + 1))) measurable_from_top
              (hφm.comp (measurable_pi_apply (k + 1)))
          have hm1 : Measurable (fun ω => ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω)) :=
            (measurable_from_top : Measurable (({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)))).comp hκm
          have hset : MeasurableSet (κ ⁻¹' {k + 1}) := hκm (measurableSet_singleton _)
          have heq : (fun ω => ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω))
              = (κ ⁻¹' {k + 1}).indicator (fun _ => (1:ℝ)) := by
            ext ω; simp [Set.indicator]
          have hi1 : Integrable (fun ω => ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω)) P := by
            rw [heq]; exact (integrable_const _).indicator hset
          refine ⟨hI.integrable_mul hi1 (hdint k hk), ?_⟩
          have h1 := hI.integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable
            (hφx (k + 1) (by omega) (by omega)).aestronglyMeasurable
          have h2 : ∫ ω, ({k + 1} : Set ℕ).indicator (fun _ => (1:ℝ)) (κ ω) ∂P = (K : ℝ)⁻¹ := by
            rw [heq, integral_indicator hset]
            simp [Measure.real, hκu (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
          rw [h2] at h1
          exact h1
        refine ⟨?_, ?_⟩
        · rw [integrable_congr hdec]
          exact integrable_finsetSum _ (fun k hk => (hterm k (Finset.mem_range.mp hk)).1)
        · rw [integral_congr_ae hdec,
            integral_finsetSum _ (fun k hk => (hterm k (Finset.mem_range.mp hk)).1),
            Finset.sum_congr rfl (fun k hk => (hterm k (Finset.mem_range.mp hk)).2), ← Finset.mul_sum]
          have h1 : ∑ k ∈ Finset.range K, ∫ ω, φ (x (k + 1) ω) ∂P ≤ K * a := by
            calc ∑ k ∈ Finset.range K, ∫ ω, φ (x (k + 1) ω) ∂P
                ≤ ∑ k ∈ Finset.range K, (a / 2 + (2 * a)⁻¹ * ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P) :=
                  Finset.sum_le_sum (fun k hk => hEd k (Finset.mem_range.mp hk))
              _ = K * (a / 2) + (2 * a)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, (φ (x (k + 1) ω)) ^ 2 ∂P := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
              _ ≤ K * (a / 2) + (2 * a)⁻¹ * (K * a ^ 2) := by
                  have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2 * a)⁻¹)
                  linarith
              _ = K * a := by field_simp; ring
          calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, φ (x (k + 1) ω) ∂P
              ≤ (K : ℝ)⁻¹ * (K * a) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = a := by field_simp
