-- Prove2me | solution 1 for PrescAnalytics.ERM.Supplement.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:44:34.686439+00:00
-- url     : https://prove2.me/submissions/d0af0153-9749-4ee1-8e7c-b63195c72849

import Mathlib
import Definitions.hex_c6.hex_55.Def_PrescAnalytics_ERM_Supplement_Prescription
import Definitions.hex_b2.hex_f7.Def_PrescAnalytics_ERM_Supplement_Mixing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics
open PrescAnalytics.ERM
open PrescAnalytics.ERM.Supplement
set_option maxHeartbeats 0

/-- Theorem 19, arXiv:1402.5481v4; both alternatives of Assumption 5 retained. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy dz : ℕ} (hdx : 0 < dx)
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, P.map (S i) = μ)
    (c : EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Z : Set (EuclideanSpace ℝ (Fin dz)))
    (Xs : Set (EuclideanSpace ℝ (Fin dx))) (Ys : Set (EuclideanSpace ℝ (Fin dy)))
    (hXs : ∀ᵐ p ∂μ, p.1 ∈ Xs) (hYs : ∀ᵐ p ∂μ, p.2 ∈ Ys)
    (h3 : PrescAnalytics.KNN.Assumption3 μ c Z)
    (h4 : PrescAnalytics.KNN.Assumption4 c Z Ys)
    (h5 : PrescAnalytics.KNN.Assumption5 μ c Z Xs Ys)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (K : KernelKind) (hdensity : (∃ f : EuclideanSpace ℝ (Fin dx) → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      μ.map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ContDiffOn ℝ 2 f (μ.map Prod.fst).support ∧
      ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ (μ.map Prod.fst).support, a ≤ f x ∧ f x ≤ b))
    (hcost : ((∀ z ∈ Z, ∃ g : ℝ, ∀ y ∈ Ys, |c z y| ≤ g) ∧
      ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dy) => c p.1 p.2)
        (Z ×ˢ Ys)))
    (hregime : LocalRegime P S dx δ) :
    OptimalAndConsistent P μ c Z (prescription (.nonnegative K) C δ c Z S) := by
      (
      classical
      have hblockTendsto : ∀ (m : ℕ → ℕ) (a : ℕ → ℝ) (L : ℝ),
          (∀ n, n ≤ m n) →
          (∀ ε > 0, ∀ᶠ n in atTop, ∀ N, m n ≤ N → N ≤ m (n + 1) → |a N - L| < ε) →
          Tendsto a atTop (𝓝 L) := by
        intro m a L hm hblocks
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hblocks ε hε)
        refine eventually_atTop.mpr ⟨m n0, ?_⟩
        intro N hN
        let n := Nat.findGreatest (fun k => m k ≤ N) N
        have hnlo : n0 ≤ n := Nat.le_findGreatest ((hm n0).trans hN) hN
        have hnm : m n ≤ N := Nat.findGreatest_spec (P := fun k => m k ≤ N) ((hm n0).trans hN) hN
        have hnup : N ≤ m (n + 1) := by
          by_cases hnN : n + 1 ≤ N
          · have hh := Nat.findGreatest_is_greatest (P := fun k => m k ≤ N)
              (show n < n + 1 by omega) hnN
            exact (lt_of_not_ge hh).le
          · exact (by omega : N ≤ n + 1).trans (hm (n + 1))
        simpa only [Real.dist_eq] using hn0 n hnlo N hnm hnup
      have hinterp : ∀ (M : ℕ → ℝ), (∀ N, M N = (N : ℝ) * bandwidth C δ N ^ dx) →
          δ * dx < 1 → ∀ p : ℕ, 0 < p → ∀ ψ : EuclideanSpace ℝ (Fin dx) → ℝ,
          Function.support ψ ⊆ Metric.closedBall 0 1 → (∀ u, |ψ u| ≤ 1) →
          (∀ ε > 0, ∃ η > 0, ∀ (r s : ℝ) (u : EuclideanSpace ℝ (Fin dx)),
            0 < r → r ≤ s → s / r - 1 < η → ‖u‖ ≤ r → |ψ (r⁻¹ • u) - ψ (s⁻¹ • u)| < ε) →
          ∀ (X : ℕ → EuclideanSpace ℝ (Fin dx)) (Hv : ℕ → ℝ)
          (x : EuclideanSpace ℝ (Fin dx)) (g ℓ L C' : ℝ) (I : ℝ → ℝ),
          0 ≤ g → (∀ i, |Hv i| ≤ g) → 0 < C' →
          Tendsto (fun n => (M ((n + 1) ^ p))⁻¹ * ∑ i ∈ Finset.range ((n + 1) ^ p),
            ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (X i - x)) * Hv i) atTop (𝓝 ℓ) →
          Tendsto (fun N : ℕ => (bandwidth C δ N ^ dx)⁻¹ * I (bandwidth C δ N)) atTop (𝓝 L) →
          Tendsto (fun n => (M ((n + 1) ^ p))⁻¹ * ∑ i ∈ Finset.range ((n + 1) ^ p),
              (if ‖X i - x‖ ≤ bandwidth C δ ((n + 1) ^ p) then (1:ℝ) else 0) -
            (M ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * I (bandwidth C δ ((n + 1) ^ p))))
            atTop (𝓝 0) →
          Tendsto (fun n => (M ((n + 1) ^ p))⁻¹ * ∑ i ∈ Finset.range ((n + 1) ^ p),
              (if ‖X i - x‖ ≤ bandwidth C δ ((n + 1 + 1) ^ p) then (1:ℝ) else 0) -
            (M ((n + 1) ^ p))⁻¹ *
              ((((n + 1) ^ p : ℕ) : ℝ) * I (bandwidth C δ ((n + 1 + 1) ^ p))))
            atTop (𝓝 0) →
          Tendsto (fun n => ((((n + 1 + 1) ^ p : ℕ) : ℝ) * bandwidth C' δ ((n + 1 + 1) ^ p) ^ dx)⁻¹ *
              ∑ i ∈ Finset.range ((n + 1 + 1) ^ p),
              (if ‖X i - x‖ ≤ bandwidth C δ ((n + 1) ^ p) then (1:ℝ) else 0) -
            ((((n + 1 + 1) ^ p : ℕ) : ℝ) * bandwidth C' δ ((n + 1 + 1) ^ p) ^ dx)⁻¹ *
              ((((n + 1 + 1) ^ p : ℕ) : ℝ) * I (bandwidth C δ ((n + 1) ^ p))))
            atTop (𝓝 0) →
          Tendsto (fun N => (M N)⁻¹ * ∑ i ∈ Finset.range N,
            ψ ((bandwidth C δ N)⁻¹ • (X i - x)) * Hv i) atTop (𝓝 ℓ) := by
        intro M hMdef hδd p hp ψ hψsupp hψbound hscale X Hv x g ℓ L C' I hg hHv hC' hT hpop hH2 hH3 hH4
        have hhpos : ∀ N : ℕ, 0 < N → 0 < bandwidth C δ N := fun N hN =>
          mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
        have hMpos : ∀ N : ℕ, 0 < N → 0 < M N := fun N hN => by
          rw [hMdef]
          exact mul_pos (by exact_mod_cast hN) (pow_pos (hhpos N hN) _)
        have hhanti : ∀ a b : ℕ, 0 < a → a ≤ b → bandwidth C δ b ≤ bandwidth C δ a := by
          intro a b ha hab
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha)
            (by exact_mod_cast hab) (by linarith)) hC.le
        have hMform : ∀ N : ℕ, 0 < N → M N = C ^ dx * (N : ℝ) ^ (1 - δ * dx) := by
          intro N hN
          have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          rw [hMdef]
          show (N : ℝ) * (C * (N : ℝ) ^ (-δ)) ^ dx = _
          rw [mul_pow, ← Real.rpow_mul_natCast hN'.le, Real.rpow_sub hN', Real.rpow_one,
            show -δ * (dx : ℝ) = -(δ * dx) by ring, Real.rpow_neg hN'.le]
          field_simp
        have hMmono : ∀ a b : ℕ, 0 < a → a ≤ b → M a ≤ M b := by
          intro a b ha hab
          rw [hMform a ha, hMform b (ha.trans_le hab)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab)
            (by linarith)) (by positivity)
        have hmpos : ∀ n : ℕ, 0 < (n + 1) ^ p := fun n => pow_pos (Nat.succ_pos n) p
        have hmle : ∀ n : ℕ, n ≤ (n + 1) ^ p := fun n =>
          (Nat.le_succ n).trans (Nat.le_self_pow hp.ne' (n + 1))
        have hmmono : ∀ n : ℕ, (n + 1) ^ p ≤ (n + 1 + 1) ^ p := fun n =>
          Nat.pow_le_pow_left (Nat.le_succ _) p
        have hmtend : Tendsto (fun n : ℕ => (n + 1) ^ p) atTop atTop :=
          tendsto_atTop_mono hmle tendsto_id
        -- the ratio of consecutive block endpoints
        have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
          simp only [add_zero] at h
          refine h.congr (fun n => ?_)
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        have hr : Tendsto (fun n : ℕ => ((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ))
            atTop (𝓝 1) := by
          have h := hq.pow p
          rw [one_pow] at h
          refine h.congr (fun n => ?_)
          push_cast
          rw [div_pow]
        have hrpos : ∀ n : ℕ, 0 < ((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ) := by
          intro n
          have h1 : (0 : ℝ) < (((n + 1 + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos (n + 1)
          have h2 : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos n
          positivity
        have hrpow : ∀ z : ℝ, Tendsto (fun n : ℕ =>
            (((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ)) ^ z) atTop (𝓝 1) := by
          intro z
          have h := hr.rpow_const (p := z) (Or.inl one_ne_zero)
          rwa [Real.one_rpow] at h
        have hhratio : ∀ n : ℕ, bandwidth C δ ((n + 1 + 1) ^ p) / bandwidth C δ ((n + 1) ^ p) =
            (((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ)) ^ (-δ) := by
          intro n
          have h1 : (0 : ℝ) < (((n + 1 + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos (n + 1)
          have h2 : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos n
          rw [Real.div_rpow h1.le h2.le]
          show C * _ / (C * _) = _
          rw [mul_div_mul_left _ _ hC.ne']
        have hMratio : ∀ n : ℕ, M ((n + 1 + 1) ^ p) / M ((n + 1) ^ p) =
            (((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ)) ^ (1 - δ * dx) := by
          intro n
          have h1 : (0 : ℝ) < (((n + 1 + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos (n + 1)
          have h2 : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos n
          rw [Real.div_rpow h1.le h2.le, hMform _ (hmpos (n + 1)), hMform _ (hmpos n)]
          rw [mul_div_mul_left _ _ (pow_pos hC dx).ne']
        have hQh : Tendsto (fun n : ℕ => bandwidth C δ ((n + 1 + 1) ^ p) /
            bandwidth C δ ((n + 1) ^ p)) atTop (𝓝 1) := by
          simpa only [hhratio] using hrpow (-δ)
        have hQh' : Tendsto (fun n : ℕ => bandwidth C δ ((n + 1) ^ p) /
            bandwidth C δ ((n + 1 + 1) ^ p)) atTop (𝓝 1) := by
          have h := hQh.inv₀ one_ne_zero
          rw [inv_one] at h
          simpa only [inv_div] using h
        have hQM : Tendsto (fun n : ℕ => M ((n + 1 + 1) ^ p) /
            M ((n + 1) ^ p)) atTop (𝓝 1) := by
          simpa only [hMratio] using hrpow (1 - δ * dx)
        have hQM' : Tendsto (fun n : ℕ => M ((n + 1) ^ p) /
            M ((n + 1 + 1) ^ p)) atTop (𝓝 1) := by
          have h := hQM.inv₀ one_ne_zero
          rw [inv_one] at h
          simpa only [inv_div] using h
        -- population ball masses along the blocks
        have hpopm : Tendsto (fun n : ℕ => (bandwidth C δ ((n + 1) ^ p) ^ dx)⁻¹ *
            I (bandwidth C δ ((n + 1) ^ p))) atTop (𝓝 L) := hpop.comp hmtend
        have hpopm1 : Tendsto (fun n : ℕ => (bandwidth C δ ((n + 1 + 1) ^ p) ^ dx)⁻¹ *
            I (bandwidth C δ ((n + 1 + 1) ^ p))) atTop (𝓝 L) :=
          hpopm.comp (tendsto_add_atTop_nat 1)
        have hnorm : ∀ (n : ℕ) (v : ℝ), (M ((n + 1) ^ p))⁻¹ *
            ((((n + 1) ^ p : ℕ) : ℝ) * v) = (bandwidth C δ ((n + 1) ^ p) ^ dx)⁻¹ * v := by
          intro n v
          have h2 : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos n
          have hb := pow_pos (hhpos _ (hmpos n)) dx
          rw [hMdef]
          field_simp
        let cnt : ℕ → ℝ → ℝ := fun k r =>
          ∑ i ∈ Finset.range k, (if ‖X i - x‖ ≤ r then (1:ℝ) else 0)
        let cn : ℕ → ℝ := fun n => (M ((n + 1) ^ p))⁻¹ *
          cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1) ^ p))
        let cn' : ℕ → ℝ := fun n => (M ((n + 1) ^ p))⁻¹ *
          cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1 + 1) ^ p))
        let en : ℕ → ℝ := fun n => (M ((n + 1) ^ p))⁻¹ *
          cnt ((n + 1 + 1) ^ p) (bandwidth C δ ((n + 1) ^ p))
        have hcn : Tendsto cn atTop (𝓝 L) := by
          have h := hH2.add hpopm
          rw [zero_add] at h
          refine h.congr (fun n => ?_)
          rw [hnorm]
          ring
        have hcn' : Tendsto cn' atTop (𝓝 L) := by
          have hlim : Tendsto (fun n : ℕ => (bandwidth C δ ((n + 1 + 1) ^ p) /
              bandwidth C δ ((n + 1) ^ p)) ^ dx * ((bandwidth C δ ((n + 1 + 1) ^ p) ^ dx)⁻¹ *
              I (bandwidth C δ ((n + 1 + 1) ^ p)))) atTop (𝓝 L) := by
            have h := (hQh.pow dx).mul hpopm1
            rwa [one_pow, one_mul] at h
          have h := hH3.add hlim
          rw [zero_add] at h
          refine h.congr (fun n => ?_)
          have hb1 := pow_pos (hhpos _ (hmpos (n + 1))) dx
          have hb2 := pow_pos (hhpos _ (hmpos n)) dx
          rw [hnorm, div_pow]
          dsimp only [cn', cnt]
          field_simp
          ring
        have hen : Tendsto en atTop (𝓝 L) := by
          let κ : ℕ → ℝ := fun n => ((((n + 1 + 1) ^ p : ℕ) : ℝ) *
            bandwidth C' δ ((n + 1 + 1) ^ p) ^ dx) / M ((n + 1) ^ p)
          have hκ : ∀ n, κ n = (C' / C) ^ dx * (M ((n + 1 + 1) ^ p) /
              M ((n + 1) ^ p)) := by
            intro n
            dsimp only [κ]
            simp only [hMdef, bandwidth]
            rw [div_pow, mul_pow, mul_pow]
            field_simp
            ring
          have hκlim : Tendsto κ atTop (𝓝 ((C' / C) ^ dx)) := by
            have h := hQM.const_mul ((C' / C) ^ dx)
            rw [mul_one] at h
            exact h.congr (fun n => (hκ n).symm)
          have h1 := hκlim.mul hH4
          rw [mul_zero] at h1
          have hlim : Tendsto (fun n : ℕ => (((((n + 1 + 1) ^ p : ℕ) : ℝ)) / (((n + 1) ^ p : ℕ) : ℝ)) *
              ((bandwidth C δ ((n + 1) ^ p) ^ dx)⁻¹ * I (bandwidth C δ ((n + 1) ^ p))))
              atTop (𝓝 L) := by
            have h := hr.mul hpopm
            rwa [one_mul] at h
          have h := h1.add hlim
          rw [zero_add] at h
          refine h.congr (fun n => ?_)
          have hm1 : (0 : ℝ) < (((n + 1 + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos (n + 1)
          have hm2 : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hmpos n
          have hb' : 0 < bandwidth C' δ ((n + 1 + 1) ^ p) :=
            mul_pos hC' (Real.rpow_pos_of_pos (by exact_mod_cast hmpos (n + 1)) _)
          have hb2 := pow_pos (hhpos _ (hmpos n)) dx
          have hb3 := pow_pos hb' dx
          dsimp only [κ, en, cnt]
          simp only [hMdef]
          field_simp
          ring
        have hL : 0 ≤ L := by
          apply ge_of_tendsto' hcn
          intro n
          apply mul_nonneg (inv_nonneg.mpr (hMpos _ (hmpos n)).le)
          apply Finset.sum_nonneg
          intro i _
          split_ifs <;> norm_num
        -- zero outside the support
        have hψzero : ∀ r : ℝ, 0 < r → ∀ u : EuclideanSpace ℝ (Fin dx), r < ‖u‖ → ψ (r⁻¹ • u) = 0 := by
          intro r hr u hu
          by_contra hne
          have hh := hψsupp hne
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)] at hh
          rw [← div_eq_inv_mul, div_le_one hr] at hh
          linarith
        -- the deterministic comparison inside one block
        have hkey : ∀ ε > 0, ∀ η > 0, (∀ (r s : ℝ) (u : EuclideanSpace ℝ (Fin dx)),
            0 < r → r ≤ s → s / r - 1 < η → ‖u‖ ≤ r → |ψ (r⁻¹ • u) - ψ (s⁻¹ • u)| < ε) →
            ∀ n N, (n + 1) ^ p ≤ N → N ≤ (n + 1 + 1) ^ p →
            bandwidth C δ ((n + 1) ^ p) / bandwidth C δ ((n + 1 + 1) ^ p) - 1 < η →
            |∑ i ∈ Finset.range N, ψ ((bandwidth C δ N)⁻¹ • (X i - x)) * Hv i -
              ∑ i ∈ Finset.range ((n + 1) ^ p),
                ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (X i - x)) * Hv i| ≤
            g * (ε * cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1) ^ p)) +
              (cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1) ^ p)) -
                cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1 + 1) ^ p))) +
              (cnt ((n + 1 + 1) ^ p) (bandwidth C δ ((n + 1) ^ p)) -
                cnt ((n + 1) ^ p) (bandwidth C δ ((n + 1) ^ p)))) := by
          intro ε hε η hη hsc n N hN1 hN2 hratio
          have hNpos : 0 < N := (hmpos n).trans_le hN1
          set a := (n + 1) ^ p with ha
          set b := (n + 1 + 1) ^ p with hb
          set hN := bandwidth C δ N with hhN
          set ha' := bandwidth C δ a with hha'
          set hb' := bandwidth C δ b with hhb'
          have hNpos' : 0 < hN := hhpos N hNpos
          have hapos : 0 < ha' := hhpos a (hmpos n)
          have hNa : hN ≤ ha' := hhanti a N (hmpos n) hN1
          have hbN : hb' ≤ hN := hhanti N b hNpos hN2
          have hratioN : ha' / hN - 1 < η := by
            have : ha' / hN ≤ ha' / hb' := div_le_div_of_nonneg_left hapos.le
              (hhpos b (hmpos (n + 1))) hbN
            linarith
          have hpt1 : ∀ u : EuclideanSpace ℝ (Fin dx), |ψ (hN⁻¹ • u) - ψ (ha'⁻¹ • u)| ≤
              ε * (if ‖u‖ ≤ ha' then (1:ℝ) else 0) +
                ((if ‖u‖ ≤ ha' then (1:ℝ) else 0) - (if ‖u‖ ≤ hb' then (1:ℝ) else 0)) := by
            intro u
            by_cases h1 : ‖u‖ ≤ hN
            · have h2 : ‖u‖ ≤ ha' := h1.trans hNa
              have h3 := hsc hN ha' u hNpos' hNa hratioN h1
              rw [if_pos h2]
              split_ifs <;> linarith
            · push_neg at h1
              rw [hψzero hN hNpos' u h1]
              by_cases h2 : ‖u‖ ≤ ha'
              · have h4 : ¬ ‖u‖ ≤ hb' := by linarith
                rw [if_pos h2, if_neg h4, zero_sub, abs_neg]
                have := hψbound (ha'⁻¹ • u)
                linarith
              · have h4 : ¬ ‖u‖ ≤ hb' := by linarith
                push_neg at h2
                rw [hψzero ha' hapos u h2, if_neg (not_le.mpr h2), if_neg h4]
                norm_num
          have hpt2 : ∀ i, |ψ (hN⁻¹ • (X i - x)) * Hv i| ≤
              g * (if ‖X i - x‖ ≤ ha' then (1:ℝ) else 0) := by
            intro i
            rw [abs_mul]
            by_cases h2 : ‖X i - x‖ ≤ ha'
            · rw [if_pos h2, mul_one]
              exact (mul_le_mul (hψbound _) (hHv i) (abs_nonneg _) zero_le_one).trans_eq (one_mul g)
            · push_neg at h2
              rw [hψzero hN hNpos' _ (hNa.trans_lt h2), abs_zero, zero_mul, if_neg (not_le.mpr h2),
                mul_zero]
          rw [← Finset.sum_range_add_sum_Ico _ hN1]
          have hsplitb : cnt b ha' = cnt a ha' + ∑ i ∈ Finset.Ico a b,
              (if ‖X i - x‖ ≤ ha' then (1:ℝ) else 0) := by
            dsimp only [cnt]
            rw [Finset.sum_range_add_sum_Ico _ (hmmono n)]
          rw [hsplitb]
          have hA : |∑ i ∈ Finset.range a, ψ (hN⁻¹ • (X i - x)) * Hv i -
              ∑ i ∈ Finset.range a, ψ (ha'⁻¹ • (X i - x)) * Hv i| ≤
              g * (ε * cnt a ha' + (cnt a ha' - cnt a hb')) := by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hc : g * (ε * cnt a ha' + (cnt a ha' - cnt a hb')) =
                ∑ i ∈ Finset.range a, g * (ε * (if ‖X i - x‖ ≤ ha' then (1:ℝ) else 0) +
                  ((if ‖X i - x‖ ≤ ha' then (1:ℝ) else 0) -
                    (if ‖X i - x‖ ≤ hb' then (1:ℝ) else 0))) := by
              dsimp only [cnt]
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hc]
            apply Finset.sum_le_sum
            intro i _
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul (hHv i) (hpt1 _) (abs_nonneg _) hg
          have hB : |∑ i ∈ Finset.Ico a N, ψ (hN⁻¹ • (X i - x)) * Hv i| ≤
              g * ∑ i ∈ Finset.Ico a b, (if ‖X i - x‖ ≤ ha' then (1:ℝ) else 0) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine (Finset.sum_le_sum (fun i _ => hpt2 i)).trans ?_
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hN2)
            intro i _ _
            split_ifs <;> linarith
          have htri : |∑ i ∈ Finset.range a, ψ (hN⁻¹ • (X i - x)) * Hv i +
              ∑ i ∈ Finset.Ico a N, ψ (hN⁻¹ • (X i - x)) * Hv i -
              ∑ i ∈ Finset.range a, ψ (ha'⁻¹ • (X i - x)) * Hv i| ≤
              |∑ i ∈ Finset.range a, ψ (hN⁻¹ • (X i - x)) * Hv i -
              ∑ i ∈ Finset.range a, ψ (ha'⁻¹ • (X i - x)) * Hv i| +
              |∑ i ∈ Finset.Ico a N, ψ (hN⁻¹ • (X i - x)) * Hv i| := by
            rw [show ∀ s t w : ℝ, s + t - w = (s - w) + t by intros; ring]
            exact abs_add_le _ _
          linarith
        have han : Tendsto (fun n => cn n - cn' n) atTop (𝓝 0) := by
          have h := hcn.sub hcn'
          rwa [sub_self] at h
        have hdn : Tendsto (fun n => en n - cn n) atTop (𝓝 0) := by
          have h := hen.sub hcn
          rwa [sub_self] at h
        have hrho : Tendsto (fun n : ℕ => (1 - M ((n + 1) ^ p) / M ((n + 1 + 1) ^ p)) *
            |(M ((n + 1) ^ p))⁻¹ * ∑ i ∈ Finset.range ((n + 1) ^ p),
              ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (X i - x)) * Hv i|) atTop (𝓝 0) := by
          have h := (hQM'.const_sub 1).mul hT.abs
          rwa [sub_self, zero_mul] at h
        apply hblockTendsto (fun n => (n + 1) ^ p) _ ℓ hmle
        intro ε' hε'
        have hA : 0 < g * (L + 1) + 1 := by positivity
        set ε := ε' / (6 * (g * (L + 1) + 1)) with hεdef
        have hε : 0 < ε := by positivity
        have hεeq : ε * (6 * (g * (L + 1) + 1)) = ε' := by
          rw [hεdef]
          field_simp
        obtain ⟨η, hη, hsc⟩ := hscale ε hε
        have hε6 : 0 < ε' / 6 := by positivity
        have hE1 : ∀ᶠ n : ℕ in atTop,
            bandwidth C δ ((n + 1) ^ p) / bandwidth C δ ((n + 1 + 1) ^ p) - 1 < η := by
          filter_upwards [hQh'.eventually (gt_mem_nhds (show (1:ℝ) < 1 + η by linarith))] with n hn
          linarith
        have hE2 : ∀ᶠ n in atTop, cn n < L + 1 := hcn.eventually (gt_mem_nhds (by linarith))
        have hE3 : ∀ᶠ n in atTop, g * |cn n - cn' n| < ε' / 6 := by
          have h := han.abs.const_mul g
          rw [abs_zero, mul_zero] at h
          exact h.eventually (gt_mem_nhds hε6)
        have hE4 : ∀ᶠ n in atTop, g * |en n - cn n| < ε' / 6 := by
          have h := hdn.abs.const_mul g
          rw [abs_zero, mul_zero] at h
          exact h.eventually (gt_mem_nhds hε6)
        have hE5 : ∀ᶠ n : ℕ in atTop, |(M ((n + 1) ^ p))⁻¹ * ∑ i ∈ Finset.range ((n + 1) ^ p),
              ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (X i - x)) * Hv i - ℓ| < ε' / 6 := by
          have h := Metric.tendsto_nhds.mp hT (ε' / 6) hε6
          simpa only [Real.dist_eq] using h
        have hE6 := hrho.eventually (gt_mem_nhds hε6)
        filter_upwards [hE1, hE2, hE3, hE4, hE5, hE6] with n h1 h2 h3 h4 h5 h6
        intro N hN1 hN2
        have hNpos : 0 < N := (hmpos n).trans_le hN1
        have hk := hkey ε hε η hη hsc n N hN1 hN2 h1
        set a := (n + 1) ^ p with ha
        set b := (n + 1 + 1) ^ p with hb
        set SN := ∑ i ∈ Finset.range N, ψ ((bandwidth C δ N)⁻¹ • (X i - x)) * Hv i with hSN
        set Sa := ∑ i ∈ Finset.range a, ψ ((bandwidth C δ a)⁻¹ • (X i - x)) * Hv i with hSa
        have hMa := hMpos a (hmpos n)
        have hMN := hMpos N hNpos
        have hMaN : M a ≤ M N := hMmono _ _ (hmpos n) hN1
        have hMNb : M N ≤ M b := hMmono _ _ hNpos hN2
        have hdecomp : (M N)⁻¹ * SN - ℓ = (M N)⁻¹ * (SN - Sa) +
            (M a / M N - 1) * ((M a)⁻¹ * Sa) +
            ((M a)⁻¹ * Sa - ℓ) := by
          field_simp
          ring
        have hb1 : |(M N)⁻¹ * (SN - Sa)| ≤
            g * (ε * cn n + (cn n - cn' n) + (en n - cn n)) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hMN)]
          calc (M N)⁻¹ * |SN - Sa| ≤ (M a)⁻¹ * |SN - Sa| :=
                mul_le_mul_of_nonneg_right (inv_anti₀ hMa hMaN) (abs_nonneg _)
            _ ≤ (M a)⁻¹ * (g * (ε * cnt a (bandwidth C δ a) +
                  (cnt a (bandwidth C δ a) - cnt a (bandwidth C δ b)) +
                  (cnt b (bandwidth C δ a) - cnt a (bandwidth C δ a)))) :=
                mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hMa.le)
            _ = g * (ε * cn n + (cn n - cn' n) + (en n - cn n)) := by
                dsimp only [cn, cn', en]
                ring
        have hb2 : |(M a / M N - 1) * ((M a)⁻¹ * Sa)| ≤
            (1 - M a / M b) * |(M a)⁻¹ * Sa| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hle : M a / M N ≤ 1 := (div_le_one hMN).mpr hMaN
          rw [abs_of_nonpos (by linarith)]
          have : M a / M b ≤ M a / M N :=
            div_le_div_of_nonneg_left hMa.le hMN hMNb
          linarith
        have hcn0 : 0 ≤ cn n := by
          apply mul_nonneg (inv_nonneg.mpr hMa.le)
          apply Finset.sum_nonneg
          intro i _
          split_ifs <;> norm_num
        have hεc : g * (ε * cn n) ≤ g * (ε * (L + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2.le hε.le) hg
        have hsplit : g * (ε * cn n + (cn n - cn' n) + (en n - cn n)) ≤
            g * (ε * cn n) + g * |cn n - cn' n| + g * |en n - cn n| := by
          have e1 := mul_le_mul_of_nonneg_left (le_abs_self (cn n - cn' n)) hg
          have e2 := mul_le_mul_of_nonneg_left (le_abs_self (en n - cn n)) hg
          nlinarith
        rw [hdecomp]
        calc _ ≤ |(M N)⁻¹ * (SN - Sa)| +
              |(M a / M N - 1) * ((M a)⁻¹ * Sa)| +
              |(M a)⁻¹ * Sa - ℓ| := abs_add_three _ _ _
          _ < ε' := by nlinarith
      have hdxR : (0 : ℝ) < dx := by exact_mod_cast hdx
      have hZclosed : IsClosed Z := h5.1
      have hopt : ∀ᵐ x ∂(μ.map Prod.fst),
          (PrescAnalytics.KNN.optSet μ c Z x).Nonempty := h3.2
      have hdata : ∀ᵐ ω ∂P, ∀ i, (S i ω).1 ∈ Xs ∧ (S i ω).2 ∈ Ys := by
        apply ae_all_iff.mpr
        intro i
        have hi : ∀ᵐ p ∂(P.map (S i)), p.1 ∈ Xs ∧ p.2 ∈ Ys := by
          rw [hS_law i]
          exact hXs.and hYs
        exact ae_of_ae_map (hS_meas i).aemeasurable hi
      have hδupper : δ < 1 / (dx : ℝ) := by
        rcases hregime with hi | ⟨hstat, γ, hγ, hmix, hbound⟩
        · exact hi.2
        · have hden : 0 < (dx : ℝ) * (γ - dx + 3) := mul_pos hdxR (by linarith)
          have hratio : (γ - dx - 3) / ((dx : ℝ) * (γ - dx + 3)) < 1 / (dx : ℝ) := by
            apply (div_lt_div_iff₀ hden hdxR).mpr
            nlinarith
          exact hbound.trans hratio
      have hregimeRates :
          (iIndepFun S P ∧ δ * (dx : ℝ) < 1) ∨
          (MarkovChainCLT.IsStrictlyStationary P S ∧
            ∃ γ r : ℝ, 1 < γ ∧ PolynomialMixingRate (MarkovChainCLT.alphaMixingCoef P S) γ ∧
              0 < r ∧ r < 1 - δ * dx ∧ 2 * δ * dx < γ * r) := by
        rcases hregime with ⟨hind, hbound⟩ | ⟨hstat, γ, hγ, hmix, hbound⟩
        · exact Or.inl ⟨hind, (lt_div_iff₀ hdxR).mp hbound⟩
        · right
          have hγpos : 0 < γ := by linarith
          have hden1 : 0 < (dx : ℝ) * (γ - dx + 3) := mul_pos hdxR (by linarith)
          have hden2 : 0 < (dx : ℝ) * (γ + 2) := mul_pos hdxR (by linarith)
          have hratio : (γ - dx - 3) / ((dx : ℝ) * (γ - dx + 3)) <
              γ / ((dx : ℝ) * (γ + 2)) := by
            apply (div_lt_div_iff₀ hden1 hden2).mpr
            have hpos := mul_pos hdxR (show 0 < 4 * γ + 2 * (dx : ℝ) + 6 by linarith)
            nlinarith
          have hh := (lt_div_iff₀ hden2).mp (hbound.trans hratio)
          have hgap : 2 * δ * dx / γ < 1 - δ * dx := by
            apply (div_lt_iff₀ hγpos).mpr
            nlinarith
          let r : ℝ := (2 * δ * dx / γ + (1 - δ * dx)) / 2
          have hrpos : 0 < r := by
            have hleft : 0 < 2 * δ * dx / γ := by positivity
            dsimp [r]
            linarith
          refine ⟨hstat, γ, r, by linarith, hmix, hrpos, ?_, ?_⟩
          · dsimp [r]
            linarith
          · rw [mul_comm γ r]
            apply (div_lt_iff₀ hγpos).mp
            dsimp [r]
            linarith
      have hpowerRates : ∃ p : ℕ, 0 < p ∧
          ((iIndepFun S P ∧ 1 < (p : ℝ) * (1 - δ * dx)) ∨
          ∃ (γ : ℝ) (q : ℕ), 1 < γ ∧ 0 < q ∧
            PolynomialMixingRate (MarkovChainCLT.alphaMixingCoef P S) γ ∧
            1 < (p : ℝ) * (1 - δ * dx) - q ∧ 1 < γ * q - 2 * p * δ * dx) := by
        rcases hregimeRates with ⟨hind, hδd⟩ | ⟨hstat, γ, r, hγ, hmix, hr, hr1, hr2⟩
        · have hgap : 0 < 1 - δ * dx := sub_pos.mpr hδd
          obtain ⟨p, hp⟩ := exists_nat_gt (1 / (1 - δ * dx))
          have hpR : 0 < (p : ℝ) := (div_pos zero_lt_one hgap).trans hp
          refine ⟨p, by exact_mod_cast hpR, Or.inl ⟨hind, ?_⟩⟩
          exact (div_lt_iff₀ hgap).mp hp
        · have hg₁ : 0 < 1 - δ * dx - r := by linarith
          have hg₂ : 0 < γ * r - 2 * δ * dx := by linarith
          obtain ⟨p, hp⟩ := exists_nat_gt (max (3 / (1 - δ * dx - r)) (2 / (γ * r - 2 * δ * dx)))
          have hp₁ : 3 / (1 - δ * dx - r) < (p : ℝ) := (le_max_left _ _).trans_lt hp
          have hp₂ : 2 / (γ * r - 2 * δ * dx) < (p : ℝ) := (le_max_right _ _).trans_lt hp
          have hpR : 0 < (p : ℝ) := (div_pos (by norm_num) hg₁).trans hp₁
          let q : ℕ := ⌈(p : ℝ) * r⌉₊
          have hpr : 0 < (p : ℝ) * r := mul_pos hpR hr
          have hqlo : (p : ℝ) * r ≤ (q : ℝ) := Nat.le_ceil _
          have hqhi : (q : ℝ) < (p : ℝ) * r + 1 := Nat.ceil_lt_add_one hpr.le
          have hqR : 0 < (q : ℝ) := hpr.trans_le hqlo
          refine ⟨p, by exact_mod_cast hpR, Or.inr ⟨γ, q, hγ, by exact_mod_cast hqR, hmix, ?_, ?_⟩⟩
          · have hh := (div_lt_iff₀ hg₁).mp hp₁
            nlinarith
          · have hh := (div_lt_iff₀ hg₂).mp hp₂
            have hhq := mul_le_mul_of_nonneg_left hqlo (by linarith : 0 ≤ γ)
            nlinarith
      have hconditionalYs : ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ y ∂μ.condKernel x, y ∈ Ys := by
        have hcomp : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.2 ∈ Ys := by
          rw [μ.disintegrate μ.condKernel]
          exact hYs
        exact Measure.ae_ae_of_ae_compProd hcomp
      have hconditionalIntegrable : ∀ᵐ x ∂(μ.map Prod.fst),
          ∀ z ∈ Z, Integrable (c z) (μ.condKernel x) := by
        filter_upwards [hconditionalYs] with x hx
        intro z hz
        have hc : ContinuousOn (c z) Ys := by
          exact hcost.2.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hz, hy⟩)
        have hm : AEMeasurable (c z) (μ.condKernel x) := by
          have hnull : NullMeasurableSet Ys (μ.condKernel x) :=
            MeasurableSet.univ.nullMeasurableSet.congr (eventuallyEq_univ.mpr hx).symm
          have hm := hc.aemeasurable₀ hnull
          rwa [Measure.restrict_eq_self_of_ae_mem hx] at hm
        obtain ⟨g, hg⟩ := hcost.1 z hz
        apply Integrable.mono' (integrable_const g) hm.aestronglyMeasurable
        filter_upwards [hx] with y hy
        simpa only [Real.norm_eq_abs] using hg y hy
      have hconditionalContinuous : ∀ᵐ x ∂(μ.map Prod.fst),
          ContinuousOn (fun z => PrescAnalytics.KNN.condCost μ c z x) Z := by
        filter_upwards [hconditionalYs, hconditionalIntegrable] with x hx hint
        apply Metric.continuousOn_iff.mpr
        intro z hz ε hε
        obtain ⟨r, hr, hcont⟩ := h4 z hz (ε / 2) (half_pos hε)
        refine ⟨r, hr, ?_⟩
        intro z' hz' hdist
        have hbound : ∀ᵐ y ∂μ.condKernel x, ‖c z' y - c z y‖ ≤ ε / 2 := by
          filter_upwards [hx] with y hy
          rw [Real.norm_eq_abs, abs_sub_comm]
          apply hcont z' hz' _ y hy
          rw [← dist_eq_norm, dist_comm]
          exact hdist.le
        have hi := norm_integral_le_of_norm_le_const hbound
        rw [integral_sub (hint z' hz') (hint z hz)] at hi
        simp only [probReal_univ, mul_one] at hi
        exact lt_of_le_of_lt (by simpa [PrescAnalytics.KNN.condCost, Real.dist_eq] using hi)
          (half_lt_self hε)
      have hsampleContinuous : ∀ᵐ ω ∂P, ∀ x N,
          ContinuousOn (PrescAnalytics.KNN.weightedCost c
            (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N) Z := by
        filter_upwards [hdata] with ω hω
        intro x N
        unfold PrescAnalytics.KNN.weightedCost PrescAnalytics.KNN.weightedMean
        apply continuousOn_finsetSum
        intro i hi
        apply ContinuousOn.const_mul
        exact hcost.2.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz, (hω i).2⟩)
      have hweightedEquicont : ∀ (w : ℕ → ℕ → ℝ)
          (ys : ℕ → EuclideanSpace ℝ (Fin dy)) (N : ℕ) (ε : ℝ),
          (∀ i < N, 0 ≤ w N i) → (∑ i ∈ Finset.range N, w N i) = 1 →
          (∀ i, ys i ∈ Ys) → ∀ z ∈ Z, ∀ z' ∈ Z,
          (∀ y ∈ Ys, |c z y - c z' y| ≤ ε) →
          |PrescAnalytics.KNN.weightedCost c w ys N z -
            PrescAnalytics.KNN.weightedCost c w ys N z'| ≤ ε := by
        intro w ys N ε hw hsum hys z hz z' hz' hdiff
        unfold PrescAnalytics.KNN.weightedCost PrescAnalytics.KNN.weightedMean
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ i ∈ Finset.range N, (w N i * c z (ys i) - w N i * c z' (ys i))| ≤
              ∑ i ∈ Finset.range N, |w N i * c z (ys i) - w N i * c z' (ys i)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range N, w N i * |c z (ys i) - c z' (ys i)| := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← mul_sub, abs_mul, abs_of_nonneg (hw i (Finset.mem_range.mp hi))]
          _ ≤ ∑ i ∈ Finset.range N, w N i * ε := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hdiff (ys i) (hys i)) (hw i (Finset.mem_range.mp hi))
          _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]
      have hweightedUniform : ∀ (w : ℕ → ℕ → ℝ)
          (ys : ℕ → EuclideanSpace ℝ (Fin dy)) (F : EuclideanSpace ℝ (Fin dz) → ℝ),
          (∀ i, ys i ∈ Ys) →
          (∀ᶠ N in atTop, (∀ i < N, 0 ≤ w N i) ∧ (∑ i ∈ Finset.range N, w N i) = 1) →
          ContinuousOn F Z →
          (∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c w ys N z) atTop (𝓝 (F z))) →
          ∀ B ⊆ Z, IsCompact B → ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ B,
            |PrescAnalytics.KNN.weightedCost c w ys N z - F z| < ε := by
        intro w ys F hys hw hF hpoint B hBZ hB ε hε
        have hlocal : ∀ z : B, ∃ r > 0, ∀ z' ∈ Z, dist z' z < r →
            |F z' - F z| < ε / 3 ∧ ∀ y ∈ Ys, |c z y - c z' y| ≤ ε / 3 := by
          intro z
          obtain ⟨r, hr, hrc⟩ := h4 z (hBZ z.property) (ε / 3) (by positivity)
          obtain ⟨s, hs, hsF⟩ := Metric.continuousWithinAt_iff.mp (hF z (hBZ z.property))
            (ε / 3) (by positivity)
          refine ⟨min r s, lt_min hr hs, ?_⟩
          intro z' hz' hdist
          constructor
          · exact (Real.dist_eq _ _).symm ▸ hsF hz' (hdist.trans_le (min_le_right _ _))
          · apply hrc z' hz'
            rw [← dist_eq_norm, dist_comm]
            exact (hdist.trans_le (min_le_left _ _)).le
        choose r hr hrlocal using hlocal
        obtain ⟨t, ht⟩ := hB.elim_finite_subcover (fun z : B => Metric.ball z (r z))
          (fun _ => Metric.isOpen_ball) (by
            intro z hz
            exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩)
        have hfinite : ∀ᶠ N in atTop, ∀ z ∈ t,
            |PrescAnalytics.KNN.weightedCost c w ys N z - F z| < ε / 3 := by
          apply (eventually_all_finset t).mpr
          intro z hz
          have hh := (Metric.tendsto_nhds.mp (hpoint z (hBZ z.property))) (ε / 3) (by positivity)
          simpa only [Real.dist_eq] using hh
        filter_upwards [hw, hfinite] with N hN hfiniteN
        intro z hz
        obtain ⟨z0, hz0t, hz0⟩ := Set.mem_iUnion₂.mp (ht hz)
        obtain ⟨hFdiff, hcdiff⟩ := hrlocal z0 z (hBZ hz) (Metric.mem_ball.mp hz0)
        have hcostdiff := hweightedEquicont w ys N (ε / 3) hN.1 hN.2 hys
          z0 (hBZ z0.property) z (hBZ hz) hcdiff
        have hcenter := hfiniteN z0 hz0t
        have htri : |PrescAnalytics.KNN.weightedCost c w ys N z - F z| ≤
            |PrescAnalytics.KNN.weightedCost c w ys N z -
              PrescAnalytics.KNN.weightedCost c w ys N z0| +
            |PrescAnalytics.KNN.weightedCost c w ys N z0 - F z0| + |F z0 - F z| := by
          calc
            _ = |(PrescAnalytics.KNN.weightedCost c w ys N z -
                PrescAnalytics.KNN.weightedCost c w ys N z0) +
                (PrescAnalytics.KNN.weightedCost c w ys N z0 - F z0) + (F z0 - F z)| := by ring_nf
            _ ≤ _ := abs_add_three _ _ _
        rw [abs_sub_comm] at hcostdiff hFdiff
        linarith
      have hpointwiseFromDense : ∀ (w : ℕ → ℕ → ℝ)
          (ys : ℕ → EuclideanSpace ℝ (Fin dy)) (F : EuclideanSpace ℝ (Fin dz) → ℝ)
          (D : Set (EuclideanSpace ℝ (Fin dz))),
          D ⊆ Z → Z ⊆ closure D → (∀ i, ys i ∈ Ys) → ContinuousOn F Z →
          (∀ᶠ N in atTop, (∀ i < N, 0 ≤ w N i) ∧ (∑ i ∈ Finset.range N, w N i) = 1) →
          (∀ z ∈ D, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c w ys N z)
            atTop (𝓝 (F z))) →
          ∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c w ys N z)
            atTop (𝓝 (F z)) := by
        intro w ys F D hDZ hZD hys hF hw hpoint z hz
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        obtain ⟨r, hr, hrc⟩ := h4 z hz (ε / 3) (by positivity)
        obtain ⟨s, hs, hsF⟩ := Metric.continuousWithinAt_iff.mp (hF z hz) (ε / 3) (by positivity)
        obtain ⟨d, hd, hdz⟩ := Metric.mem_closure_iff.mp (hZD hz) (min r s) (lt_min hr hs)
        have hdcost : ∀ y ∈ Ys, |c z y - c d y| ≤ ε / 3 := by
          apply hrc d (hDZ hd)
          rw [← dist_eq_norm]
          exact (hdz.trans_le (min_le_left _ _)).le
        have hdF : |F d - F z| < ε / 3 := by
          have hh := hsF (hDZ hd) (by simpa only [dist_comm] using hdz.trans_le (min_le_right r s))
          simpa only [Real.dist_eq] using hh
        have hcenter := Metric.tendsto_nhds.mp (hpoint d hd) (ε / 3) (by positivity)
        filter_upwards [hw, hcenter] with N hN hNd
        have hcostdiff := hweightedEquicont w ys N (ε / 3) hN.1 hN.2 hys z hz d (hDZ hd) hdcost
        have htri1 := abs_sub_le (PrescAnalytics.KNN.weightedCost c w ys N z)
          (PrescAnalytics.KNN.weightedCost c w ys N d) (F z)
        have htri2 := abs_sub_le (PrescAnalytics.KNN.weightedCost c w ys N d) (F d) (F z)
        rw [Real.dist_eq] at hNd ⊢
        linarith
      have htrapping : ∀ (w : ℕ → ℕ → ℝ)
          (ys : ℕ → EuclideanSpace ℝ (Fin dy)) (F : EuclideanSpace ℝ (Fin dz) → ℝ),
          (∀ i, ys i ∈ Ys) →
          (∀ᶠ N in atTop, (∀ i < N, 0 ≤ w N i) ∧ (∑ i ∈ Finset.range N, w N i) = 1) →
          (∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c w ys N z) atTop (𝓝 (F z))) →
          (Bornology.IsBounded Z ∨ ∃ p > 0, ∀ M : ℝ, ∃ D ⊆ Ys, ∃ R : ℝ,
            (∀ z ∈ Z, R ≤ ‖z‖ → ∀ y ∈ D, M ≤ c z y) ∧
            ∀ᶠ N in atTop, p ≤ PrescAnalytics.KNN.weightedMeasure w ys N D) →
          ∀ zs ∈ Z, ∃ B : Set (EuclideanSpace ℝ (Fin dz)),
            IsCompact B ∧ zs ∈ B ∧ B ⊆ Z ∧
            (∀ᶠ N in atTop, ∀ z ∈ Z, z ∉ B →
              PrescAnalytics.KNN.weightedCost c w ys N zs <
                PrescAnalytics.KNN.weightedCost c w ys N z) := by
        intro w ys F hys hw hpoint htail zs hzs
        by_cases hbounded : Bornology.IsBounded Z
        · exact ⟨Z, Metric.isCompact_of_isClosed_isBounded hZclosed hbounded, hzs, Set.Subset.rfl,
            Filter.Eventually.of_forall (fun N z hz hnot => (hnot hz).elim)⟩
        rcases h5.2.2 with hbounded' | ⟨hbelow, hcoercive⟩
        · exact (hbounded hbounded').elim
        obtain ⟨p, hp, hfamily⟩ := htail.resolve_left hbounded
        obtain ⟨b, r0, hbelow⟩ := hbelow
        let M : ℝ := b + (|F zs| + |b| + 2) / p
        have hMp : 0 ≤ M - b := by
          have hh : 0 ≤ (|F zs| + |b| + 2) / p := div_nonneg (by positivity) hp.le
          dsimp [M]
          linarith
        have hMlarge : b + (M - b) * p > F zs + 1 := by
          dsimp [M]
          field_simp
          nlinarith [le_abs_self (F zs), neg_abs_le b]
        obtain ⟨D, hDY, r1, hr1, hmass⟩ := hfamily M
        let R : ℝ := max (max r0 r1) ‖zs‖
        let B : Set (EuclideanSpace ℝ (Fin dz)) := Z ∩ Metric.closedBall 0 R
        have hBcompact : IsCompact B := (isCompact_closedBall 0 R).inter_left hZclosed
        have hzsB : zs ∈ B := by
          refine ⟨hzs, ?_⟩
          simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right (max r0 r1) ‖zs‖
        refine ⟨B, hBcompact, hzsB, Set.inter_subset_left, ?_⟩
        have hupper : ∀ᶠ N in atTop, PrescAnalytics.KNN.weightedCost c w ys N zs < F zs + 1 :=
          (hpoint zs hzs).eventually (eventually_lt_nhds (by linarith))
        filter_upwards [hw, hmass, hupper] with N hN hmassN hupperN
        intro z hz hnot
        have hnorm : R < ‖z‖ := by
          by_contra hn
          apply hnot
          exact ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt hn⟩
        have hr0z : r0 ≤ ‖z‖ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hnorm.le
        have hr1z : r1 ≤ ‖z‖ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hnorm.le
        have hlower : b + (M - b) * PrescAnalytics.KNN.weightedMeasure w ys N D ≤
            PrescAnalytics.KNN.weightedCost c w ys N z := by
          have hi : ∀ i ∈ Finset.range N,
              w N i * (b + (M - b) * D.indicator 1 (ys i)) ≤ w N i * c z (ys i) := by
            intro i hi
            apply mul_le_mul_of_nonneg_left _ (hN.1 i (Finset.mem_range.mp hi))
            by_cases hyD : ys i ∈ D
            · simpa only [Set.indicator_of_mem hyD, Pi.one_apply, mul_one, add_sub_cancel] using
                hr1 z hz hr1z (ys i) hyD
            · simpa only [Set.indicator_of_notMem hyD, mul_zero, add_zero] using
                hbelow z hz hr0z (ys i) (hys i)
          have hsum := Finset.sum_le_sum hi
          calc
            b + (M - b) * PrescAnalytics.KNN.weightedMeasure w ys N D =
                ∑ i ∈ Finset.range N, w N i * (b + (M - b) * D.indicator 1 (ys i)) := by
              unfold PrescAnalytics.KNN.weightedMeasure PrescAnalytics.KNN.weightedMean
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              rw [hN.2, one_mul]
              rw [Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ ≤ PrescAnalytics.KNN.weightedCost c w ys N z := hsum
        have hlowermass := mul_le_mul_of_nonneg_left hmassN hMp
        linarith
      have hminimizers : ∀ (F : EuclideanSpace ℝ (Fin dz) → ℝ)
          (Fn : ℕ → EuclideanSpace ℝ (Fin dz) → ℝ)
          (B : Set (EuclideanSpace ℝ (Fin dz))),
          IsCompact B → B.Nonempty → B ⊆ Z → ContinuousOn F Z →
          (∀ N, ContinuousOn (Fn N) Z) →
          (∃ zref ∈ B, ∀ᶠ N in atTop, ∀ z ∈ Z, z ∉ B → Fn N zref < Fn N z) →
          (∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ B, |Fn N z - F z| < ε) →
          (∃ zstar ∈ B, zstar ∈ {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'}) →
          (∀ᶠ N in atTop, {z | z ∈ Z ∧ ∀ z' ∈ Z, Fn N z ≤ Fn N z'}.Nonempty) ∧
          ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
            (∀ᶠ N in atTop, zN N ∈ {z | z ∈ Z ∧ ∀ z' ∈ Z, Fn N z ≤ Fn N z'}) →
            (∀ zstar ∈ {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'},
              Tendsto (fun N => F (zN N)) atTop (𝓝 (F zstar))) ∧
            Tendsto (fun N => Metric.infDist (zN N)
              {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'}) atTop (𝓝 0) := by
        intro F Fn B hB hBne hBZ hF hFn htrap hunif hstar
        obtain ⟨zref, hzref, htrap⟩ := htrap
        obtain ⟨zs, hzsB, hzsZ, hzsmin⟩ := hstar
        have hattain : ∀ᶠ N in atTop,
            {z | z ∈ Z ∧ ∀ z' ∈ Z, Fn N z ≤ Fn N z'}.Nonempty := by
          filter_upwards [htrap] with N hN
          obtain ⟨z, hz, hmin⟩ := hB.exists_isMinOn hBne ((hFn N).mono hBZ)
          refine ⟨z, hBZ hz, ?_⟩
          intro z' hz'
          by_cases hz'B : z' ∈ B
          · exact hmin hz'B
          · exact (hmin hzref).trans (hN z' hz' hz'B).le
        refine ⟨hattain, ?_⟩
        intro zN hzN
        have hzNB : ∀ᶠ N in atTop, zN N ∈ B := by
          filter_upwards [hzN, htrap] with N hN hT
          by_contra hnB
          exact (not_lt_of_ge (hN.2 zref (hBZ hzref))) (hT (zN N) hN.1 hnB)
        have hvalues : Tendsto (fun N => F (zN N)) atTop (𝓝 (F zs)) := by
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          filter_upwards [hzN, hzNB, hunif (ε / 3) (by positivity)] with N hN hNB hU
          have h1 := hU (zN N) hNB
          have h2 := hU zs hzsB
          have hmin := hN.2 zs hzsZ
          have htrue := hzsmin (zN N) hN.1
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htrue)]
          have hh1 := (abs_lt.mp h1).1
          have hh2 := (abs_lt.mp h2).2
          linarith
        constructor
        · intro zstar hzstar
          have heq : F zstar = F zs := le_antisymm (hzstar.2 zs hzsZ) (hzsmin zstar hzstar.1)
          simpa only [heq] using hvalues
        · apply Metric.tendsto_nhds.mpr
          intro ε hε
          let T : Set (EuclideanSpace ℝ (Fin dz)) :=
            B ∩ {z | ε ≤ Metric.infDist z {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'}}
          have hTcompact : IsCompact T :=
            hB.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
          by_cases hTne : T.Nonempty
          · obtain ⟨zt, hzt, hztmin⟩ := hTcompact.exists_isMinOn hTne
              (hF.mono (fun z hz => hBZ hz.1))
            have hstrict : F zs < F zt := by
              have hle := hzsmin zt (hBZ hzt.1)
              apply lt_of_le_of_ne hle
              intro heq
              have hzopt : zt ∈ {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'} :=
                ⟨hBZ hzt.1, fun z hz => heq ▸ hzsmin z hz⟩
              have hd := Metric.infDist_zero_of_mem hzopt
              have hh : ε ≤ Metric.infDist zt {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'} := hzt.2
              rw [hd] at hh
              linarith
            have hεv : 0 < F zt - F zs := sub_pos.mpr hstrict
            filter_upwards [hzN, hzNB, hunif ((F zt - F zs) / 3) (by positivity)]
              with N hN hNB hU
            have hdist : Metric.infDist (zN N)
                {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'} < ε := by
              by_contra hn
              have hNT : zN N ∈ T := ⟨hNB, le_of_not_gt hn⟩
              have hlower : F zt ≤ F (zN N) := hztmin hNT
              have h1 := (abs_lt.mp (hU (zN N) hNB)).1
              have h2 := (abs_lt.mp (hU zs hzsB)).2
              have hmin := hN.2 zs hzsZ
              linarith
            simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hdist
          · filter_upwards [hzNB] with N hNB
            have hdist : Metric.infDist (zN N)
                {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'} < ε := by
              by_contra hn
              exact hTne ⟨zN N, hNB, le_of_not_gt hn⟩
            simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hdist
      let normalize : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun a N i =>
        if i < N then a N i / (∑ j ∈ Finset.range N, a N j) else 0
      have hnormalizeSum : ∀ (a : ℕ → ℕ → ℝ) (N : ℕ),
          (∑ i ∈ Finset.range N, a N i) ≠ 0 →
          (∑ i ∈ Finset.range N, normalize a N i) = 1 := by
        intro a N ha
        simp only [normalize]
        simp only [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]
        rw [← Finset.sum_div, div_self ha]
      have hnormalizeTransfer : ∀ (a q : ℕ → ℕ → ℝ),
          (∀ N i, 0 ≤ a N i) → (∀ᶠ N in atTop, 0 < ∑ i ∈ Finset.range N, a N i) →
          (∀ ε > 0, ∀ᶠ N in atTop, ∀ i < N, a N i ≠ 0 → |q N i - 1| ≤ ε) →
          (∀ᶠ N in atTop,
            (∀ i < N, 0 ≤ normalize (fun N i => a N i * q N i) N i) ∧
            (∑ i ∈ Finset.range N, normalize (fun N i => a N i * q N i) N i) = 1) ∧
          ∀ (h : ℕ → ℝ) (g v : ℝ), (∀ i, |h i| ≤ g) →
            Tendsto (fun N => ∑ i ∈ Finset.range N, normalize a N i * h i) atTop (𝓝 v) →
            Tendsto (fun N => ∑ i ∈ Finset.range N,
              normalize (fun N i => a N i * q N i) N i * h i) atTop (𝓝 v) := by
        intro a q ha hpos hsmall
        let w := normalize a
        let r : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, w N i * q N i
        have hw0 : ∀ N i, 0 ≤ w N i := by
          intro N i
          dsimp [w, normalize]
          split_ifs
          · exact div_nonneg (ha N i) (Finset.sum_nonneg (fun j hj => ha N j))
          · exact le_rfl
        have hw1 : ∀ᶠ N in atTop, ∑ i ∈ Finset.range N, w N i = 1 := by
          filter_upwards [hpos] with N hN
          exact hnormalizeSum a N hN.ne'
        have hbound : ∀ (h : ℕ → ℝ) (g ε : ℝ) (N : ℕ),
            (∀ i, |h i| ≤ g) → 0 ≤ ε →
            (∑ i ∈ Finset.range N, w N i) = 1 →
            (∀ i < N, a N i ≠ 0 → |q N i - 1| ≤ ε) →
            |∑ i ∈ Finset.range N, w N i * (q N i - 1) * h i| ≤ ε * g := by
          intro h g ε N hh hε hsum hq
          calc
            |∑ i ∈ Finset.range N, w N i * (q N i - 1) * h i| ≤
                ∑ i ∈ Finset.range N, |w N i * (q N i - 1) * h i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range N, w N i * (ε * g) := by
              apply Finset.sum_le_sum
              intro i hi
              by_cases hai : a N i = 0
              · simp [w, normalize, hai]
              · rw [abs_mul, abs_mul, abs_of_nonneg (hw0 N i)]
                have hqi := hq i (Finset.mem_range.mp hi) hai
                have hg : 0 ≤ g := (abs_nonneg (h i)).trans (hh i)
                nlinarith [mul_le_mul hqi (hh i) (abs_nonneg (h i)) hε,
                  mul_nonneg (hw0 N i) (sub_nonneg.mpr
                    (mul_le_mul hqi (hh i) (abs_nonneg (h i)) hε))]
            _ = ε * g := by rw [← Finset.sum_mul, hsum, one_mul]
        have hr : Tendsto r atTop (𝓝 1) := by
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          filter_upwards [hw1, hsmall (ε / 2) (by positivity)] with N hN hq
          have hh := hbound (fun _ => 1) 1 (ε / 2) N (fun i => by norm_num) (by positivity) hN hq
          have heq : (∑ i ∈ Finset.range N, w N i * (q N i - 1) * 1) = r N - 1 := by
            simp only [mul_one, mul_sub, mul_one, Finset.sum_sub_distrib, r, hN]
          rw [heq] at hh
          rw [Real.dist_eq]
          linarith
        have hrpos : ∀ᶠ N in atTop, 0 < r N := hr.eventually (eventually_gt_nhds (by norm_num))
        have hrscale : ∀ N,
            r N = (∑ i ∈ Finset.range N, a N i * q N i) /
              (∑ i ∈ Finset.range N, a N i) := by
          intro N
          dsimp [r, w, normalize]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (Finset.mem_range.mp hi)]
          ring
        have hscorepos : ∀ᶠ N in atTop, 0 < ∑ i ∈ Finset.range N, a N i * q N i := by
          filter_upwards [hpos, hrpos] with N hN hrN
          rw [hrscale] at hrN
          exact (div_pos_iff.mp hrN).resolve_right (by intro h; linarith [h.2]) |>.1
        have hweights : ∀ᶠ N in atTop,
            (∀ i < N, 0 ≤ normalize (fun N i => a N i * q N i) N i) ∧
            (∑ i ∈ Finset.range N, normalize (fun N i => a N i * q N i) N i) = 1 := by
          filter_upwards [hscorepos, hsmall (1 / 2) (by norm_num)] with N hN hq
          refine ⟨?_, hnormalizeSum (fun N i => a N i * q N i) N hN.ne'⟩
          intro i hi
          dsimp [normalize]
          rw [if_pos hi]
          apply div_nonneg _ hN.le
          by_cases hai : a N i = 0
          · simp [hai]
          · have hh := (abs_le.mp (hq i hi hai)).1
            exact mul_nonneg (ha N i) (by linarith)
        refine ⟨hweights, ?_⟩
        intro h g v hh hlim
        let u : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, w N i * q N i * h i
        have hu : Tendsto (fun N => u N - ∑ i ∈ Finset.range N, w N i * h i) atTop (𝓝 0) := by
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          have hg : 0 ≤ g := (abs_nonneg (h 0)).trans (hh 0)
          filter_upwards [hw1, hsmall (ε / (2 * (g + 1))) (by positivity)] with N hN hq
          have hB := hbound h g (ε / (2 * (g + 1))) N hh (by positivity) hN hq
          have heq : u N - (∑ i ∈ Finset.range N, w N i * h i) =
              ∑ i ∈ Finset.range N, w N i * (q N i - 1) * h i := by
            dsimp [u]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [Real.dist_eq, sub_zero, heq]
          have hεg : ε / (2 * (g + 1)) * g < ε := by
            rw [div_mul_eq_mul_div]
            apply (div_lt_iff₀ (by positivity : 0 < 2 * (g + 1))).mpr
            nlinarith
          exact hB.trans_lt hεg
        have hulim : Tendsto u atTop (𝓝 v) := by
          have := hu.add hlim
          simpa only [w, sub_add_cancel, zero_add] using this
        have hratio := hulim.div hr (by norm_num : (1 : ℝ) ≠ 0)
        simp only [div_one] at hratio
        apply hratio.congr'
        filter_upwards [hpos] with N hN
        have huformula : u N = (∑ i ∈ Finset.range N, a N i * q N i * h i) /
            (∑ i ∈ Finset.range N, a N i) := by
          dsimp [u, w, normalize]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (Finset.mem_range.mp hi)]
          ring
        change u N / r N = _
        rw [huformula, hrscale, div_div_div_cancel_right₀ hN.ne']
        dsimp [normalize]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (Finset.mem_range.mp hi)]
        ring
      have hkernelNonneg : ∀ {d : ℕ} (L : KernelKind) (u : EuclideanSpace ℝ (Fin d)),
          0 ≤ kernel L u := by
        intro d L u
        unfold kernel
        split_ifs with hu
        · cases L with
          | naive => norm_num
          | epanechnikov => nlinarith [norm_nonneg u]
          | tricubic =>
            have hh : 0 ≤ 1 - ‖u‖ ^ 3 := by
              have := pow_le_pow_left₀ (norm_nonneg u) hu 3
              norm_num at this
              linarith
            exact pow_nonneg hh _
        · exact le_rfl
      have hbandwidthPos : ∀ N : ℕ, 0 < N → 0 < bandwidth C δ N := by
        intro N hN
        exact mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
      let massScale : ℕ → ℝ := fun N => (N : ℝ) * bandwidth C δ N ^ dx
      have hmassScalePos : ∀ᶠ N in atTop, 0 < massScale N := by
        filter_upwards [eventually_gt_atTop 0] with N hN
        exact mul_pos (by exact_mod_cast hN) (pow_pos (hbandwidthPos N hN) _)
      have hbandwidthZero : Tendsto (bandwidth C δ) atTop (𝓝 0) := by
        have hh := (tendsto_rpow_neg_atTop hδ).comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
        change Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-δ)) atTop (𝓝 0)
        simpa only [mul_zero, Function.comp_def] using hh.const_mul C
      have hbandwidthGT : Tendsto (bandwidth C δ) atTop (𝓝[>] (0 : ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨hbandwidthZero, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with N hN
        exact hbandwidthPos N hN
      have hpopulationBias : ∀ z ∈ Z, ∀ᵐ x ∂(μ.map Prod.fst),
          Tendsto (fun N => ⨍ u in Metric.closedBall x (bandwidth C δ N),
            PrescAnalytics.KNN.condCost μ c z u ∂(μ.map Prod.fst)) atTop
            (𝓝 (PrescAnalytics.KNN.condCost μ c z x)) := by
        intro z hz
        have hint : Integrable (fun x => PrescAnalytics.KNN.condCost μ c z x) (μ.map Prod.fst) :=
          (h3.1 z hz).integral_condKernel
        have hd := (Besicovitch.vitaliFamily (μ.map Prod.fst)).ae_tendsto_average hint.locallyIntegrable
        filter_upwards [hd] with x hx
        exact hx.comp ((Besicovitch.tendsto_filterAt (μ.map Prod.fst) x).comp hbandwidthGT)
      have hkernelCont : ∀ L : KernelKind,
          ContinuousOn (kernel (d := dx) L) (Metric.closedBall 0 1) := by
        intro L
        have hh : ∀ u : EuclideanSpace ℝ (Fin dx), u ∈ Metric.closedBall 0 1 → ‖u‖ ≤ 1 := by
          intro u hu
          simpa only [Metric.mem_closedBall, dist_zero_right] using hu
        cases L with
        | naive =>
          apply (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin dx) => (1 : ℝ))).continuousOn.congr
          intro u hu
          simp only [kernel, if_pos (hh u hu), Pi.sub_apply, Pi.pow_apply]
        | epanechnikov =>
          apply ((continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin dx) => (1 : ℝ))).sub (continuous_norm.pow 2)).continuousOn.congr
          intro u hu
          simp only [kernel, if_pos (hh u hu), Pi.sub_apply, Pi.pow_apply]
        | tricubic =>
          apply (((continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin dx) => (1 : ℝ))).sub (continuous_norm.pow 3)).pow 3).continuousOn.congr
          intro u hu
          simp only [kernel, if_pos (hh u hu), Pi.sub_apply, Pi.pow_apply]
      have hkernelMeas : ∀ L : KernelKind, Measurable (kernel (d := dx) L) := by
        intro L
        cases L <;> unfold kernel
        · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
            measurable_const measurable_const
        · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
            (measurable_const.sub (measurable_norm.pow_const 2)) measurable_const
        · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
            ((measurable_const.sub (measurable_norm.pow_const 3)).pow_const 3) measurable_const
      have hkernelSupport : ∀ L : KernelKind,
          Function.support (kernel (d := dx) L) ⊆ Metric.closedBall 0 1 := by
        intro L u hu
        by_contra hn
        have hn' : ¬ ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hn
        exact hu (by simp only [kernel, if_neg hn'])
      have hkernelBound : ∀ L : KernelKind, ∀ u : EuclideanSpace ℝ (Fin dx), kernel L u ≤ 1 := by
        intro L u
        unfold kernel
        split_ifs with hu
        · cases L with
          | naive => exact le_rfl
          | epanechnikov => nlinarith [sq_nonneg ‖u‖]
          | tricubic =>
            have hn : 0 ≤ ‖u‖ ^ 3 := pow_nonneg (norm_nonneg u) 3
            have hp : ‖u‖ ^ 3 ≤ 1 := by
              simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg u) hu 3
            have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ‖u‖ ^ 3)
              (by linarith : 1 - ‖u‖ ^ 3 ≤ 1) 3
            simpa only [one_pow] using hh
        · norm_num
      have hkernelPositive : ∀ L : KernelKind, ∀ u : EuclideanSpace ℝ (Fin dx),
          ‖u‖ < 1 → 0 < kernel L u := by
        intro L u hu
        unfold kernel
        rw [if_pos hu.le]
        cases L with
        | naive => norm_num
        | epanechnikov => nlinarith [norm_nonneg u]
        | tricubic =>
          apply pow_pos
          have hh : ‖u‖ ^ 3 < 1 := by
            simpa only [one_pow] using pow_lt_pow_left₀ hu (norm_nonneg u) (by norm_num : 3 ≠ 0)
          linarith
      have hkernelNeg : ∀ L : KernelKind, ∀ u : EuclideanSpace ℝ (Fin dx), kernel L (-u) = kernel L u := by
        intro L u
        simp only [kernel, norm_neg]
      have hkernelIntegrable : ∀ L : KernelKind, Integrable (kernel (d := dx) L) volume := by
        intro L
        exact (integrableOn_iff_integrable_of_support_subset (hkernelSupport L)).mp
          ((hkernelCont L).integrableOn_compact (isCompact_closedBall 0 1))
      have hfirstIntegrable : ∀ L : KernelKind, ∀ a : Fin dx,
          Integrable (fun u : EuclideanSpace ℝ (Fin dx) => kernel L u * u a) volume := by
        intro L a
        have hs : Function.support (fun u : EuclideanSpace ℝ (Fin dx) => kernel L u * u a) ⊆
            Metric.closedBall 0 1 := (Function.support_mul_subset_left _ _).trans (hkernelSupport L)
        apply (integrableOn_iff_integrable_of_support_subset hs).mp
        exact ((hkernelCont L).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).continuousOn).integrableOn_compact
          (isCompact_closedBall 0 1)
      have hsecondIntegrable : ∀ L : KernelKind, ∀ a b : Fin dx,
          Integrable (fun u : EuclideanSpace ℝ (Fin dx) => kernel L u * u a * u b) volume := by
        intro L a b
        have hs : Function.support (fun u : EuclideanSpace ℝ (Fin dx) => kernel L u * u a * u b) ⊆
            Metric.closedBall 0 1 := (Function.support_mul_subset_left _ _).trans
              ((Function.support_mul_subset_left _ _).trans (hkernelSupport L))
        apply (integrableOn_iff_integrable_of_support_subset hs).mp
        exact (((hkernelCont L).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).continuousOn).mul
          (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) b).continuousOn).integrableOn_compact (isCompact_closedBall 0 1)
      have hfirstIntegralZero : ∀ L : KernelKind, ∀ a : Fin dx,
          (∫ u : EuclideanSpace ℝ (Fin dx), kernel L u * u a) = 0 := by
        intro L a
        have hh := integral_neg_eq_self (f := fun u : EuclideanSpace ℝ (Fin dx) => kernel L u * u a)
          (μ := volume)
        simp only [hkernelNeg, PiLp.neg_apply, mul_neg] at hh
        rw [integral_neg] at hh
        linarith
      let momentMatrix : Matrix (Fin dx) (Fin dx) ℝ := fun a b =>
        ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * u a * u b
      have hmomentMatrixSymm : momentMatrix.IsHermitian := by
        ext a b
        change (∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * u b * u a) =
          ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * u a * u b
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by ring)
      have hquadraticIntegral : ∀ v : Fin dx → ℝ,
          dotProduct (star v) (Matrix.mulVec momentMatrix v) =
          ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (∑ a, v a * u a) ^ 2 := by
        intro v
        have hform : ∀ u : EuclideanSpace ℝ (Fin dx),
            kernel K u * (∑ a, v a * u a) ^ 2 =
            ∑ a : Fin dx, ∑ b : Fin dx, v a * (kernel K u * u a * u b) * v b := by
          intro u
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
        simp_rw [hform]
        have hi : ∀ a b : Fin dx, Integrable (fun u : EuclideanSpace ℝ (Fin dx) =>
            v a * (kernel K u * u a * u b) * v b) volume := by
          intro a b
          exact ((hsecondIntegrable K a b).const_mul (v a)).mul_const (v b)
        rw [integral_finsetSum _ (fun a ha => integrable_finsetSum _ (fun b hb => hi a b))]
        simp_rw [integral_finsetSum _ (fun b hb => hi _ b), integral_mul_const, integral_const_mul]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, momentMatrix, Pi.star_apply, star_trivial, mul_assoc]
      have hmomentMatrixPosDef : momentMatrix.PosDef := by
        apply Matrix.PosDef.of_dotProduct_mulVec_pos hmomentMatrixSymm
        intro v hv
        rw [hquadraticIntegral]
        let q : EuclideanSpace ℝ (Fin dx) → ℝ := fun u => kernel K u * (∑ a, v a * u a) ^ 2
        have hlin : Continuous (fun u : EuclideanSpace ℝ (Fin dx) => ∑ a, v a * u a) := by
          apply continuous_finsetSum
          intro a ha
          exact (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).const_mul (v a)
        have hq : Integrable q volume := by
          have hs : Function.support q ⊆ Metric.closedBall 0 1 :=
            (Function.support_mul_subset_left _ _).trans (hkernelSupport K)
          apply (integrableOn_iff_integrable_of_support_subset hs).mp
          exact ((hkernelCont K).mul (hlin.pow 2).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)
        have hqnonneg : 0 ≤ q := fun u => mul_nonneg (hkernelNonneg K u) (sq_nonneg _)
        apply (integral_pos_iff_support_of_nonneg hqnonneg hq).mpr
        have hv' : ∃ a, v a ≠ 0 := by
          by_contra hn
          push_neg at hn
          exact hv (funext hn)
        obtain ⟨a, ha⟩ := hv'
        let u0 : EuclideanSpace ℝ (Fin dx) := EuclideanSpace.single a (1 / 2)
        have hu0 : ‖u0‖ < 1 := by norm_num [u0]
        let U : Set (EuclideanSpace ℝ (Fin dx)) := Metric.ball 0 1 ∩
          {u | (∑ b, v b * u b) ≠ 0}
        have hUopen : IsOpen U := Metric.isOpen_ball.inter (hlin.isOpen_preimage _ isOpen_compl_singleton)
        have hUmem : u0 ∈ U := by
          refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hu0, ?_⟩
          simp only [Set.mem_setOf_eq, u0, PiLp.single_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact mul_ne_zero ha (by norm_num)
        have hUsub : U ⊆ Function.support q := by
          intro u hu
          change kernel K u * (∑ a, v a * u a) ^ 2 ≠ 0
          apply mul_ne_zero
          · exact (hkernelPositive K u (by simpa only [Metric.mem_ball, dist_zero_right] using hu.1)).ne'
          · exact pow_ne_zero _ hu.2
        exact (hUopen.measure_pos volume ⟨u0, hUmem⟩).trans_le (measure_mono hUsub)
      have hmomentMatrixDet : momentMatrix.det ≠ 0 := by
        exact ((Matrix.isUnit_iff_isUnit_det momentMatrix).mp hmomentMatrixPosDef.isUnit).ne_zero
      have hactiveCoordinate : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N i,
          0 < N → kernelScore K C δ xs x N i ≠ 0 → ∀ b : Fin dx,
          |((xs i - x) b) / bandwidth C δ N| ≤ 1 := by
        intro xs x N i hN hki b
        have hnorm : ‖(bandwidth C δ N)⁻¹ • (xs i - x)‖ ≤ 1 := by
          by_contra hn
          have hz : kernelScore K C δ xs x N i = 0 := by
            simp only [kernelScore, kernel, if_neg hn]
          exact hki hz
        have hb := (PiLp.norm_apply_le ((bandwidth C δ N)⁻¹ • (xs i - x)) b).trans hnorm
        simpa only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hb
      have hcorrectionIdentity : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N i,
          localCorrection K C δ xs x N i - 1 =
            -(∑ a : Fin dx, ∑ b : Fin dx,
              (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) *
                (localMatrix K C δ xs x N)⁻¹ a b * (xs i - x) b) := by
        intro xs x N i
        unfold localCorrection
        have hsum : (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j *
              (∑ a : Fin dx, ∑ b : Fin dx,
                (xs j - x) a * (localMatrix K C δ xs x N)⁻¹ a b * (xs i - x) b)) =
            ∑ a : Fin dx, ∑ b : Fin dx,
              (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) *
                (localMatrix K C δ xs x N)⁻¹ a b * (xs i - x) b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [hsum]
        ring
      have hcorrectionFromMoments : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x
          (s : ℕ → ℝ),
          (∀ᶠ N in atTop, 0 < s N) →
          (∀ a : Fin dx, Tendsto (fun N =>
            (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) /
              (s N * bandwidth C δ N)) atTop (𝓝 0)) →
          (∃ D > 0, ∀ᶠ N in atTop, ∀ a b : Fin dx,
            |(s N * bandwidth C δ N ^ 2) * (localMatrix K C δ xs x N)⁻¹ a b| ≤ D) →
          ∀ ε > 0, ∀ᶠ N in atTop, ∀ i < N, kernelScore K C δ xs x N i ≠ 0 →
            |localCorrection K C δ xs x N i - 1| ≤ ε := by
        intro xs x s hs hm hM ε hε
        obtain ⟨D, hD, hM⟩ := hM
        let η : ℝ := ε / ((dx : ℝ) ^ 2 * D)
        have hη : 0 < η := div_pos hε (mul_pos (sq_pos_of_pos hdxR) hD)
        have hsmall : ∀ᶠ N in atTop, ∀ a : Fin dx,
            |(∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) /
              (s N * bandwidth C δ N)| < η := by
          apply Filter.eventually_all.mpr
          intro a
          have hh := Metric.tendsto_nhds.mp (hm a) η hη
          simpa only [Real.dist_eq, sub_zero] using hh
        filter_upwards [hs, hM, hsmall, eventually_gt_atTop 0] with N hsN hMN hsmallN hN
        intro i hi hki
        have hh : 0 < bandwidth C δ N := hbandwidthPos N hN
        rw [hcorrectionIdentity, abs_neg]
        calc
          |∑ a : Fin dx, ∑ b : Fin dx,
              (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) *
                (localMatrix K C δ xs x N)⁻¹ a b * (xs i - x) b| ≤
              ∑ a : Fin dx, ∑ b : Fin dx, η * D := by
            apply le_trans (Finset.abs_sum_le_sum_abs _ _)
            apply Finset.sum_le_sum
            intro a ha
            apply le_trans (Finset.abs_sum_le_sum_abs _ _)
            apply Finset.sum_le_sum
            intro b hb
            have heq :
                (∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) *
                    (localMatrix K C δ xs x N)⁻¹ a b * (xs i - x) b =
                ((∑ j ∈ Finset.range N, kernelScore K C δ xs x N j * (xs j - x) a) /
                    (s N * bandwidth C δ N)) *
                  ((s N * bandwidth C δ N ^ 2) * (localMatrix K C δ xs x N)⁻¹ a b) *
                  (((xs i - x) b) / bandwidth C δ N) := by
              field_simp
              <;> ring
            rw [heq, abs_mul, abs_mul]
            have h1 := (hsmallN a).le
            have h2 := hMN a b
            have h3 := hactiveCoordinate xs x N i hN hki b
            have h12 := mul_le_mul h1 h2 (abs_nonneg _) hη.le
            have h123 := mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hη.le hD.le)
            simpa only [mul_one] using h123
          _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [η]
            field_simp
            <;> ring
      have hscaledInverseBound : ∀ (A : ℕ → Matrix (Fin dx) (Fin dx) ℝ)
          (t : ℕ → ℝ) (Q : Matrix (Fin dx) (Fin dx) ℝ),
          (∀ᶠ N in atTop, 0 < t N) →
          Tendsto (fun N => (t N)⁻¹ • A N) atTop (𝓝 Q) → Q.det ≠ 0 →
          ∃ D > 0, ∀ᶠ N in atTop, ∀ a b : Fin dx, |t N * (A N)⁻¹ a b| ≤ D := by
        intro A t Q ht hlim hQ
        letI : NormedAddCommGroup (Matrix (Fin dx) (Fin dx) ℝ) := Matrix.normedAddCommGroup
        let B : ℕ → Matrix (Fin dx) (Fin dx) ℝ := fun N => (t N)⁻¹ • A N
        have hInv : Tendsto (fun N => (B N)⁻¹) atTop (𝓝 Q⁻¹) := by
          have hc : ContinuousAt (Inv.inv : Matrix (Fin dx) (Fin dx) ℝ → _) Q := by
            apply continuousAt_matrix_inv
            simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hQ)
          exact hc.tendsto.comp hlim
        have hdet : Tendsto (fun N => (B N).det) atTop (𝓝 Q.det) :=
          (continuous_id.matrix_det.tendsto Q).comp hlim
        have hdetne : ∀ᶠ N in atTop, (B N).det ≠ 0 :=
          hdet.eventually (eventually_ne_nhds hQ)
        have hnorm : ∀ᶠ N in atTop, ‖(B N)⁻¹‖ ≤ ‖Q⁻¹‖ + 1 :=
          hInv.norm.eventually (eventually_le_nhds (by linarith))
        refine ⟨‖Q⁻¹‖ + 2, by positivity, ?_⟩
        filter_upwards [ht, hdetne, hnorm] with N htN hdetN hnormN
        intro a b
        letI : Invertible (t N) := invertibleOfNonzero htN.ne'
        have hAN : A N = t N • B N := by
          dsimp [B]
          rw [smul_smul, mul_inv_cancel₀ htN.ne', one_smul]
        have hinv : t N • (A N)⁻¹ = (B N)⁻¹ := by
          rw [hAN, Matrix.inv_smul (B N) (t N) (isUnit_iff_ne_zero.mpr hdetN)]
          simp only [invOf_eq_inv, smul_smul, mul_inv_cancel₀ htN.ne', one_smul]
        have hentry : |t N * (A N)⁻¹ a b| ≤ ‖(B N)⁻¹‖ := by
          have heq := congrArg (fun M : Matrix (Fin dx) (Fin dx) ℝ => M a b) hinv
          change t N * (A N)⁻¹ a b = (B N)⁻¹ a b at heq
          rw [heq, ← Real.norm_eq_abs]
          exact Matrix.norm_entry_le_entrywise_sup_norm (B N)⁻¹
        linarith
      obtain ⟨p, hp, hcases⟩ := hpowerRates
      have hgeneralLocal : ∀ C : ℝ, 0 < C →
          ∀ F : ℕ → EuclideanSpace ℝ (Fin dx) →
            (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → ℝ,
          ∀ g : ℝ, 0 ≤ g →
          (∀ n, Measurable (Function.uncurry (F n))) →
          (∀ n x q, |F n x q| ≤ g) →
          (∀ n x, Function.support (F n x) ⊆
            Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          Tendsto (fun n => ((((n + 1) ^ p : ℕ) : ℝ) * bandwidth C δ ((n + 1) ^ p) ^ dx)⁻¹ *
            (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) -
            ((((n + 1) ^ p : ℕ) : ℝ) * bandwidth C δ ((n + 1) ^ p) ^ dx)⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * ∫ q, F n x q ∂μ))
            atTop (𝓝 0) := by
        intro C hC
        have hbandwidthPos : ∀ N : ℕ, 0 < N → 0 < bandwidth C δ N := by
          intro N hN
          exact mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
        let massScale : ℕ → ℝ := fun N => (N : ℝ) * bandwidth C δ N ^ dx
        have halphaSetBound : ∀ (n k : ℕ) (A B : Set Ω),
            MeasurableSet[MarkovChainCLT.processSigma S (Set.Iic k)] A →
            MeasurableSet[MarkovChainCLT.processSigma S (Set.Ici (k + n))] B →
            |(P (A ∩ B)).toReal - (P A).toReal * (P B).toReal| ≤
              MarkovChainCLT.alphaMixingCoef P S n := by
          intro n k A B hA hB
          unfold MarkovChainCLT.alphaMixingCoef
          apply le_csSup
          · refine ⟨1, ?_⟩
            intro r hr
            obtain ⟨k', A', B', hA', hB', rfl⟩ := hr
            have h1 : 0 ≤ (P (A' ∩ B')).toReal := ENNReal.toReal_nonneg
            have h2 : (P (A' ∩ B')).toReal ≤ 1 := measureReal_le_one
            have h3 : 0 ≤ (P A').toReal := ENNReal.toReal_nonneg
            have h4 : (P A').toReal ≤ 1 := measureReal_le_one
            have h5 : 0 ≤ (P B').toReal := ENNReal.toReal_nonneg
            have h6 : (P B').toReal ≤ 1 := measureReal_le_one
            apply abs_le.mpr
            constructor <;> nlinarith
          · exact ⟨k, A, B, hA, hB, rfl⟩
        have halphaNonneg : ∀ n : ℕ, 0 ≤ MarkovChainCLT.alphaMixingCoef P S n := by
          intro n
          have hh := halphaSetBound n 0 ∅ ∅
            (@MeasurableSet.empty Ω (MarkovChainCLT.processSigma S (Set.Iic 0)))
            (@MeasurableSet.empty Ω (MarkovChainCLT.processSigma S (Set.Ici (0 + n))))
          simpa only [Set.empty_inter, measure_empty, ENNReal.toReal_zero, zero_mul,
            sub_zero, abs_zero] using hh
        have halphaAntitone : Antitone (MarkovChainCLT.alphaMixingCoef P S) := by
          intro n m hnm
          unfold MarkovChainCLT.alphaMixingCoef
          apply csSup_le
          · exact ⟨0, 0, ∅, ∅,
              @MeasurableSet.empty Ω (MarkovChainCLT.processSigma S (Set.Iic 0)),
              @MeasurableSet.empty Ω (MarkovChainCLT.processSigma S (Set.Ici (0 + m))), by simp⟩
          · intro r hr
            obtain ⟨k, A, B, hA, hB, rfl⟩ := hr
            apply halphaSetBound n k A B hA
            have hle : MarkovChainCLT.processSigma S (Set.Ici (k + m)) ≤
                MarkovChainCLT.processSigma S (Set.Ici (k + n)) := by
              unfold MarkovChainCLT.processSigma
              apply iSup_le
              intro i
              apply iSup_le
              intro hi
              change k + m ≤ i at hi
              exact le_iSup_of_le i (le_iSup_of_le
                (show i ∈ Set.Ici (k + n) by change k + n ≤ i; omega) le_rfl)
            exact hle _ hB
        have hprocessPast : ∀ (i k : ℕ), i ≤ k →
            Measurable[MarkovChainCLT.processSigma S (Set.Iic k)] (S i) := by
          intro i k hik
          apply measurable_iff_comap_le.mpr
          exact le_iSup_of_le i (le_iSup_of_le hik le_rfl)
        have hprocessFuture : ∀ (i k : ℕ), k ≤ i →
            Measurable[MarkovChainCLT.processSigma S (Set.Ici k)] (S i) := by
          intro i k hki
          apply measurable_iff_comap_le.mpr
          exact le_iSup_of_le i (le_iSup_of_le hki le_rfl)
        have halphaCoordinates : ∀ (i j : ℕ), i ≤ j →
            ∀ U V : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            MeasurableSet U → MeasurableSet V →
            |(P ((S i ⁻¹' U) ∩ (S j ⁻¹' V))).toReal -
                (P (S i ⁻¹' U)).toReal * (P (S j ⁻¹' V)).toReal| ≤
              MarkovChainCLT.alphaMixingCoef P S (j - i) := by
          intro i j hij U V hU hV
          apply halphaSetBound (j - i) i
          · exact hU.preimage (hprocessPast i i le_rfl)
          · have hj : i + (j - i) ≤ j := by omega
            exact hV.preimage (hprocessFuture j (i + (j - i)) hj)
        have hindicatorVariance : ∀ A : Set Ω, MeasurableSet A →
            Var[A.indicator (1 : Ω → ℝ); P] = (P A).toReal - (P A).toReal ^ 2 := by
          intro A hA
          have hLp : MemLp (A.indicator (1 : Ω → ℝ)) 2 P :=
            MemLp.indicator hA (memLp_const 1)
          have hsq : (A.indicator (1 : Ω → ℝ)) ^ 2 = A.indicator (1 : Ω → ℝ) := by
            funext ω
            by_cases hω : ω ∈ A <;> simp [hω]
          rw [variance_eq_sub hLp, hsq, integral_indicator_one hA]
          rfl
        have hindicatorCovariance : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
            cov[A.indicator (1 : Ω → ℝ), B.indicator (1 : Ω → ℝ); P] =
              (P (A ∩ B)).toReal - (P A).toReal * (P B).toReal := by
          intro A B hA hB
          have hLpA : MemLp (A.indicator (1 : Ω → ℝ)) 2 P := MemLp.indicator hA (memLp_const 1)
          have hLpB : MemLp (B.indicator (1 : Ω → ℝ)) 2 P := MemLp.indicator hB (memLp_const 1)
          have hmul : A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) =
              (A ∩ B).indicator (1 : Ω → ℝ) := by
            funext ω
            by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
          rw [covariance_eq_sub hLpA hLpB, hmul, integral_indicator_one (hA.inter hB),
            integral_indicator_one hA, integral_indicator_one hB]
          rfl
        have hiidCountVariance : iIndepFun S P →
            ∀ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            MeasurableSet U → ∀ N : ℕ,
            Var[(∑ i ∈ Finset.range N, (fun ω => U.indicator (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ)) (S i ω))); P] ≤
              (N : ℝ) * (μ U).toReal := by
          intro hind U hU N
          let X : ℕ → Ω → ℝ := fun i ω => U.indicator (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ)) (S i ω)
          have hXi : ∀ i, X i = (S i ⁻¹' U).indicator (1 : Ω → ℝ) := by
            intro i
            funext ω
            by_cases hω : S i ω ∈ U <;> simp [X, hω]
          have hLp : ∀ i ∈ Finset.range N, MemLp (X i) 2 P := by
            intro i hi
            rw [hXi]
            exact MemLp.indicator (hU.preimage (hS_meas i)) (memLp_const 1)
          have hPair : Set.Pairwise (↑(Finset.range N)) (fun i j => IndepFun (X i) (X j) P) := by
            intro i hi j hj hij
            simpa only [X, Function.comp_def] using (hind.indepFun hij).comp
              ((measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ))).indicator hU)
              ((measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ))).indicator hU)
          change Var[(∑ i ∈ Finset.range N, X i); P] ≤ _
          rw [IndepFun.variance_sum hLp hPair]
          calc
            ∑ i ∈ Finset.range N, Var[X i; P] ≤ ∑ i ∈ Finset.range N, (μ U).toReal := by
              apply Finset.sum_le_sum
              intro i hi
              rw [hXi, hindicatorVariance _ (hU.preimage (hS_meas i))]
              have hlaw : P (S i ⁻¹' U) = μ U := by
                rw [← hS_law i, Measure.map_apply (hS_meas i) hU]
              rw [hlaw]
              exact sub_le_self _ (sq_nonneg _)
            _ = (N : ℝ) * (μ U).toReal := by simp
        have hmixCountVariance : ∀ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            MeasurableSet U → ∀ N r : ℕ,
            Var[(∑ i ∈ Finset.range N, (fun ω => U.indicator (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ)) (S i ω))); P] ≤
              (N : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * (μ U).toReal +
                (N : ℝ) * MarkovChainCLT.alphaMixingCoef P S r) := by
          intro U hU N r
          let X : ℕ → Ω → ℝ := fun i ω => U.indicator (fun _ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => (1 : ℝ)) (S i ω)
          have hXi : ∀ i, X i = (S i ⁻¹' U).indicator (1 : Ω → ℝ) := by
            intro i
            funext ω
            by_cases hω : S i ω ∈ U <;> simp [X, hω]
          have hLp : ∀ i ∈ Finset.range N, MemLp (X i) 2 P := by
            intro i hi
            rw [hXi]
            exact MemLp.indicator (hU.preimage (hS_meas i)) (memLp_const 1)
          have hlaw : ∀ i, P (S i ⁻¹' U) = μ U := by
            intro i
            rw [← hS_law i, Measure.map_apply (hS_meas i) hU]
          have hcovRare : ∀ i j, cov[X i, X j; P] ≤ (μ U).toReal := by
            intro i j
            rw [hXi, hXi, hindicatorCovariance _ _ (hU.preimage (hS_meas i))
              (hU.preimage (hS_meas j)), hlaw, hlaw]
            have hinter : (P ((S i ⁻¹' U) ∩ (S j ⁻¹' U))).toReal ≤ (μ U).toReal := by
              rw [← hlaw i]
              exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
            nlinarith
          have hcovMix : ∀ i j, r ≤ Nat.dist i j →
              cov[X i, X j; P] ≤ MarkovChainCLT.alphaMixingCoef P S r := by
            intro i j hr
            rcases le_total i j with hij | hji
            · have hh := halphaCoordinates i j hij U U hU hU
              rw [← hindicatorCovariance _ _ (hU.preimage (hS_meas i)) (hU.preimage (hS_meas j)),
                ← hXi i, ← hXi j] at hh
              exact (le_abs_self _).trans (hh.trans (halphaAntitone (by
                simpa only [Nat.dist_eq_sub_of_le hij] using hr)))
            · have hh := halphaCoordinates j i hji U U hU hU
              rw [← hindicatorCovariance _ _ (hU.preimage (hS_meas j)) (hU.preimage (hS_meas i)),
                ← hXi j, ← hXi i, covariance_comm] at hh
              exact (le_abs_self _).trans (hh.trans (halphaAntitone (by
                simpa only [Nat.dist_comm i j, Nat.dist_eq_sub_of_le hji] using hr)))
          have hrow : ∀ i, (∑ j ∈ Finset.range N, cov[X i, X j; P]) ≤
              ((2 * r + 1 : ℕ) : ℝ) * (μ U).toReal +
                (N : ℝ) * MarkovChainCLT.alphaMixingCoef P S r := by
            intro i
            have hpoint : ∀ j ∈ Finset.range N, cov[X i, X j; P] ≤
                (if j ∈ Finset.Icc (i - r) (i + r) then (μ U).toReal else 0) +
                  MarkovChainCLT.alphaMixingCoef P S r := by
              intro j hj
              by_cases hnear : j ∈ Finset.Icc (i - r) (i + r)
              · rw [if_pos hnear]
                exact (hcovRare i j).trans (le_add_of_nonneg_right (halphaNonneg r))
              · rw [if_neg hnear, zero_add]
                apply hcovMix i j
                simp only [Finset.mem_Icc, not_and_or, not_le] at hnear
                rcases hnear with hleft | hright
                · rw [Nat.dist_comm i j, Nat.dist_eq_sub_of_le (by omega : j ≤ i)]
                  omega
                · rw [Nat.dist_eq_sub_of_le (by omega : i ≤ j)]
                  omega
            have hcard : ((Finset.range N).filter (fun j => j ∈ Finset.Icc (i - r) (i + r))).card ≤ 2 * r + 1 := by
              apply le_trans (Finset.card_le_card (show
                (Finset.range N).filter (fun j => j ∈ Finset.Icc (i - r) (i + r)) ⊆
                  Finset.Icc (i - r) (i + r) from fun j hj => (Finset.mem_filter.mp hj).2))
              rw [Nat.card_Icc]
              omega
            have hcardR : (((Finset.range N).filter (fun j => j ∈ Finset.Icc (i - r) (i + r))).card : ℝ) ≤
                ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            calc
              ∑ j ∈ Finset.range N, cov[X i, X j; P] ≤
                  ∑ j ∈ Finset.range N, ((if j ∈ Finset.Icc (i - r) (i + r) then (μ U).toReal else 0) +
                    MarkovChainCLT.alphaMixingCoef P S r) := Finset.sum_le_sum hpoint
              _ = ((Finset.range N).filter (fun j => j ∈ Finset.Icc (i - r) (i + r))).card *
                  (μ U).toReal + (N : ℝ) * MarkovChainCLT.alphaMixingCoef P S r := by
                simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
                  nsmul_eq_mul, Finset.card_range]
              _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcardR
                (show 0 ≤ (μ U).toReal from ENNReal.toReal_nonneg)) le_rfl
          change Var[(∑ i ∈ Finset.range N, X i); P] ≤ _
          rw [variance_sum' hLp]
          calc
            _ ≤ ∑ i ∈ Finset.range N, (((2 * r + 1 : ℕ) : ℝ) * (μ U).toReal +
                (N : ℝ) * MarkovChainCLT.alphaMixingCoef P S r) :=
              Finset.sum_le_sum (fun i hi => hrow i)
            _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hvarianceBC : ∀ (X : ℕ → Ω → ℝ), (∀ n, MemLp (X n) 2 P) →
            Summable (fun n => Var[X n; P]) →
            ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - ∫ ω', X n ω' ∂P) atTop (𝓝 0) := by
          intro X hX hvar
          have hborel : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
              ¬(1 / (k + 1 : ℝ) ≤ |X n ω - ∫ ω', X n ω' ∂P|) := by
            intro k
            have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
            apply ae_eventually_notMem
            have hs := (hvar.div_const ((1 / (k + 1 : ℝ)) ^ 2)).tsum_ofReal_lt_top
            apply ne_of_lt
            apply lt_of_le_of_lt _ hs
            exact ENNReal.tsum_le_tsum (fun n => meas_ge_le_variance_div_sq (hX n) hε)
          filter_upwards [ae_all_iff.mpr hborel] with ω hω
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          filter_upwards [hω k] with n hn
          rw [Real.dist_eq, sub_zero]
          exact (lt_of_not_ge hn).trans hk
        have hcountBC : ∀ (m : ℕ → ℕ) (t : ℕ → ℝ)
            (U : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
            (b : ℕ → ℝ), (∀ n, MeasurableSet (U n)) →
            (∀ n, Var[(∑ i ∈ Finset.range (m n),
              (fun ω => (U n).indicator (fun _ => (1 : ℝ)) (S i ω))); P] ≤ b n) →
            Summable (fun n => (t n)⁻¹ ^ 2 * b n) →
            ∀ᵐ ω ∂P, Tendsto (fun n =>
              (t n)⁻¹ * (∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal)) atTop (𝓝 0) := by
          intro m t U b hU hb hsum
          let Y : ℕ → Ω → ℝ := fun n ω =>
            ∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω)
          let X : ℕ → Ω → ℝ := fun n ω => (t n)⁻¹ * Y n ω
          have hYi : ∀ n i, Integrable (fun ω => (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) P := by
            intro n i
            have heq : (fun ω => (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) =
                (S i ⁻¹' U n).indicator (fun _ => (1 : ℝ)) := by
              funext ω
              by_cases hω : S i ω ∈ U n <;> simp [hω]
            rw [heq]
            exact (integrable_const 1).indicator ((hU n).preimage (hS_meas i))
          have hX : ∀ n, MemLp (X n) 2 P := by
            intro n
            apply MemLp.const_mul
            have hsm : AEStronglyMeasurable (Y n) P := by
              exact (integrable_finsetSum (Finset.range (m n)) (fun i hi => hYi n i)).aestronglyMeasurable
            apply MemLp.of_bound hsm (m n : ℝ)
            apply Filter.Eventually.of_forall
            intro ω
            rw [Real.norm_eq_abs]
            dsimp [Y]
            calc
              _ ≤ ∑ i ∈ Finset.range (m n), |(U n).indicator (fun _ => (1 : ℝ)) (S i ω)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i ∈ Finset.range (m n), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro i hi
                by_cases hω : S i ω ∈ U n <;> simp [hω]
              _ = (m n : ℝ) := by simp
          have hvar : Summable (fun n => Var[X n; P]) := by
            apply Summable.of_nonneg_of_le (fun n => variance_nonneg (X n) P) _ hsum
            intro n
            change Var[fun ω => (t n)⁻¹ * Y n ω; P] ≤ _
            rw [variance_const_mul]
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have hYe : Y n = ∑ i ∈ Finset.range (m n),
                (fun ω => (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) := by
              funext ω
              simp only [Y, Finset.sum_apply]
            rw [hYe]
            exact hb n
          have hmean : ∀ n, (∫ ω, X n ω ∂P) = (t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal) := by
            intro n
            dsimp [X, Y]
            rw [integral_const_mul, integral_finsetSum _ (fun i hi => hYi n i)]
            congr 1
            have heach : ∀ i, (∫ ω, (U n).indicator (fun _ => (1 : ℝ)) (S i ω) ∂P) =
                (μ (U n)).toReal := by
              intro i
              have heq : (fun ω => (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) =
                  (S i ⁻¹' U n).indicator (fun _ => (1 : ℝ)) := by
                funext ω
                by_cases hω : S i ω ∈ U n <;> simp [hω]
              rw [heq]
              change (∫ ω, (S i ⁻¹' U n).indicator (1 : Ω → ℝ) ω ∂P) = _
              rw [integral_indicator_one ((hU n).preimage (hS_meas i))]
              change (P (S i ⁻¹' U n)).toReal = (μ (U n)).toReal
              congr 1
              rw [← hS_law i, Measure.map_apply (hS_meas i) (hU n)]
            simp only [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hh := hvarianceBC X hX hvar
          simpa only [hmean, X, Y] using hh
        have hdensityBound : ∃ b > 0,
            μ.map Prod.fst ≤ ENNReal.ofReal b • (volume : Measure (EuclideanSpace ℝ (Fin dx))) := by
          obtain ⟨f, hfmeas, hfnonneg, hμf, hfcont, a, b, ha, hab⟩ := hdensity
          let M := μ.map Prod.fst
          have hMne : M ≠ 0 := by
            intro hz
            have hm : M Set.univ = 1 := by
              simp only [M, Measure.map_apply measurable_fst MeasurableSet.univ,
                Set.preimage_univ, measure_univ]
            rw [hz] at hm
            simpa using hm
          obtain ⟨x0, hx0⟩ := Measure.nonempty_support hMne
          have hb : 0 < b := ha.trans_le ((hab x0 hx0).1.trans (hab x0 hx0).2)
          refine ⟨b, hb, ?_⟩
          have hsupport : IsClosed M.support := Measure.isClosed_support
          have heq : M = volume.withDensity (M.support.indicator (fun x => ENNReal.ofReal (f x))) := by
            rw [withDensity_indicator hsupport.measurableSet,
              ← restrict_withDensity hsupport.measurableSet, ← hμf]
            exact (Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae).symm
          change M ≤ _
          rw [heq, ← withDensity_const]
          apply withDensity_mono
          apply Filter.Eventually.of_forall
          intro x
          by_cases hx : x ∈ M.support
          · rw [Set.indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal (hab x hx).2
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
        have hballMassBound : ∃ B > 0, ∀ x : EuclideanSpace ℝ (Fin dx), ∀ r : ℝ,
            0 ≤ r → (μ (Prod.fst ⁻¹' Metric.closedBall x r)).toReal ≤ B * r ^ dx := by
          obtain ⟨b, hb, hdom⟩ := hdensityBound
          let V : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1)).toReal
          have hV : 0 ≤ V := ENNReal.toReal_nonneg
          refine ⟨b * (V + 1), mul_pos hb (by positivity), ?_⟩
          intro x r hr
          have hle := Measure.le_iff.mp hdom (Metric.closedBall x r) (Metric.isClosed_closedBall.measurableSet :
            MeasurableSet (Metric.closedBall x r))
          rw [Measure.map_apply measurable_fst Metric.isClosed_closedBall.measurableSet] at hle
          have hfin : (ENNReal.ofReal b • (volume : Measure (EuclideanSpace ℝ (Fin dx))))
              (Metric.closedBall x r) ≠ ⊤ := by
            simp only [Measure.smul_apply, smul_eq_mul]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (isCompact_closedBall x r).measure_ne_top
          have hleR := ENNReal.toReal_mono hfin hle
          simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hb.le] at hleR
          have hvol : (volume (Metric.closedBall x r)).toReal = r ^ dx * V := by
            simpa only [measureReal_def, finrank_euclideanSpace, Fintype.card_fin, V] using
              Measure.addHaar_real_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin dx))) x hr
          rw [hvol] at hleR
          exact hleR.trans (by nlinarith [pow_nonneg hr dx])
        have hiidCountSubsequence : iIndepFun S P →
            ∀ (m : ℕ → ℕ) (t : ℕ → ℝ) (U : ℕ → Set
              (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (v : ℕ → ℝ),
            (∀ n, MeasurableSet (U n)) → (∀ n, (μ (U n)).toReal ≤ v n) →
            Summable (fun n => (t n)⁻¹ ^ 2 * (m n : ℝ) * v n) →
            ∀ᵐ ω ∂P, Tendsto (fun n =>
              (t n)⁻¹ * (∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal)) atTop (𝓝 0) := by
          intro hind m t U v hU hv hsum
          apply hcountBC m t U (fun n => (m n : ℝ) * v n) hU
          · intro n
            exact (hiidCountVariance hind (U n) (hU n) (m n)).trans
              (mul_le_mul_of_nonneg_left (hv n) (Nat.cast_nonneg _))
          · simpa only [mul_assoc] using hsum
        have hmixCountSubsequence : ∀ (m k : ℕ → ℕ) (t : ℕ → ℝ)
            (U : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
            (v : ℕ → ℝ), (∀ n, MeasurableSet (U n)) →
            (∀ n, (μ (U n)).toReal ≤ v n) →
            Summable (fun n => (t n)⁻¹ ^ 2 * (m n : ℝ) * (2 * (k n : ℝ) + 1) * v n) →
            Summable (fun n => (t n)⁻¹ ^ 2 * (m n : ℝ) ^ 2 *
              MarkovChainCLT.alphaMixingCoef P S (k n)) →
            ∀ᵐ ω ∂P, Tendsto (fun n =>
              (t n)⁻¹ * (∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal)) atTop (𝓝 0) := by
          intro m k t U v hU hv hsum₁ hsum₂
          apply hcountBC m t U (fun n => (m n : ℝ) *
            ((2 * (k n : ℝ) + 1) * v n + (m n : ℝ) *
              MarkovChainCLT.alphaMixingCoef P S (k n))) hU
          · intro n
            have hh := hmixCountVariance (U n) (hU n) (m n) (k n)
            push_cast at hh
            exact hh.trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (hv n) (by positivity : 0 ≤ 2 * (k n : ℝ) + 1)) le_rfl)
              (Nat.cast_nonneg _))
          · convert hsum₁.add hsum₂ using 1
            funext n
            ring
        have hmassFormula : ∀ N : ℕ, 0 < N →
            massScale N = C ^ dx * (N : ℝ) ^ (1 - δ * dx) := by
          intro N hN
          have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
          calc
            massScale N = (N : ℝ) * (C * (N : ℝ) ^ (-δ)) ^ dx := rfl
            _ = C ^ dx * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((-δ) * dx)) := by
              rw [Real.rpow_one, Real.rpow_mul_natCast hNR.le]
              ring
            _ = C ^ dx * (N : ℝ) ^ (1 - δ * dx) := by
              rw [← Real.rpow_add hNR]
              congr 2
              ring
        have hmassPowerFormula : ∀ p n : ℕ,
            massScale ((n + 1) ^ p) = C ^ dx * (n + 1 : ℝ) ^ ((p : ℝ) * (1 - δ * dx)) := by
          intro p n
          have hn : 0 < (n + 1 : ℝ) := by positivity
          rw [hmassFormula _ (pow_pos (by omega) p)]
          have heq : (((n + 1) ^ p : ℕ) : ℝ) = (n + 1 : ℝ) ^ (p : ℝ) := by simp
          rw [heq, ← Real.rpow_mul hn.le]
        have hshiftedPSum : ∀ a : ℝ, a < -1 → Summable (fun n : ℕ => (n + 1 : ℝ) ^ a) := by
          intro a ha
          have hh := (Real.summable_nat_rpow.mpr ha).comp_injective
            (fun i j h => Nat.add_right_cancel (show i + 1 = j + 1 from h))
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hh
        have hiidMassSummable : ∀ p : ℕ, 1 < (p : ℝ) * (1 - δ * dx) →
            Summable (fun n : ℕ => (massScale ((n + 1) ^ p))⁻¹) := by
          intro p hp
          have hh := (hshiftedPSum (-((p : ℝ) * (1 - δ * dx))) (by linarith)).mul_left (C ^ dx)⁻¹
          convert! hh using 1
          funext n
          rw [hmassPowerFormula, mul_inv_rev, ← Real.rpow_neg (by positivity : 0 ≤ (n + 1 : ℝ))]
          ring
        have hiidLocalCounts : iIndepFun S P → ∀ p : ℕ,
            1 < (p : ℝ) * (1 - δ * dx) →
            ∀ x : EuclideanSpace ℝ (Fin dx),
            ∀ V : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            (∀ n, MeasurableSet (V n)) →
            (∀ n, V n ⊆ Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
            ∀ᵐ ω ∂P, Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
              (∑ i ∈ Finset.range ((n + 1) ^ p), (V n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * (μ (V n)).toReal))
              atTop (𝓝 0) := by
          intro hind p hp x V hV hVs
          obtain ⟨B, hB, hBall⟩ := hballMassBound
          apply hiidCountSubsequence hind (fun n => (n + 1) ^ p)
            (fun n => massScale ((n + 1) ^ p)) V
            (fun n => B * bandwidth C δ ((n + 1) ^ p) ^ dx) hV
          · intro n
            exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hVs n))).trans
              (hBall x _ ((hbandwidthPos _ (pow_pos (by omega) p)).le))
          · have hh := (hiidMassSummable p hp).mul_left B
            convert! hh using 1
            funext n
            have hN : 0 < (n + 1) ^ p := pow_pos (by omega) p
            have hNR : (0 : ℝ) < ((n + 1) ^ p : ℕ) := by exact_mod_cast hN
            have hb := hbandwidthPos _ hN
            dsimp [massScale]
            field_simp
            <;> ring
        have hmixMassSummable : ∀ (p q : ℕ) (γ : ℝ),
            0 < q → PolynomialMixingRate (MarkovChainCLT.alphaMixingCoef P S) γ →
            1 < (p : ℝ) * (1 - δ * dx) - q →
            1 < γ * q - 2 * p * δ * dx →
            Summable (fun n : ℕ => ((massScale ((n + 1) ^ p))⁻¹ ^ 2 *
              (((n + 1) ^ p : ℕ) : ℝ) * (2 * (((n + 1) ^ q : ℕ) : ℝ) + 1) *
              bandwidth C δ ((n + 1) ^ p) ^ dx)) ∧
            Summable (fun n : ℕ => (massScale ((n + 1) ^ p))⁻¹ ^ 2 *
              (((n + 1) ^ p : ℕ) : ℝ) ^ 2 *
              MarkovChainCLT.alphaMixingCoef P S ((n + 1) ^ q)) := by
          intro p q γ hq hmix hnear hfar
          have hbase : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
          have hident : ∀ k n : ℕ, (((n + 1) ^ k : ℕ) : ℝ) *
              (massScale ((n + 1) ^ p))⁻¹ =
              (C ^ dx)⁻¹ * (n + 1 : ℝ) ^ ((k : ℝ) - p * (1 - δ * dx)) := by
            intro k n
            rw [hmassPowerFormula, mul_inv_rev]
            rw [show (((n + 1) ^ k : ℕ) : ℝ) = (n + 1 : ℝ) ^ (k : ℝ) by simp]
            rw [Real.rpow_sub (hbase n)]
            ring
          have hnNear : Summable (fun n : ℕ => (C ^ dx)⁻¹ *
              (n + 1 : ℝ) ^ ((q : ℝ) - p * (1 - δ * dx))) :=
            (hshiftedPSum _ (by linarith)).mul_left _
          have hNear : Summable (fun n : ℕ => (((n + 1) ^ q : ℕ) : ℝ) *
              (massScale ((n + 1) ^ p))⁻¹) := by simpa only [hident] using hnNear
          constructor
          · apply Summable.of_nonneg_of_le (fun n => by dsimp [massScale, bandwidth]; positivity) _ (hNear.mul_left 3)
            intro n
            have hm : 0 < (n + 1) ^ p := pow_pos (by omega) p
            have hb := hbandwidthPos _ hm
            have hqone : (1 : ℝ) ≤ (((n + 1) ^ q : ℕ) : ℝ) := by
              exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ n + 1))
            have hscale : 0 < massScale ((n + 1) ^ p) := mul_pos (by exact_mod_cast hm) (pow_pos hb _)
            have heq : (massScale ((n + 1) ^ p))⁻¹ ^ 2 * (((n + 1) ^ p : ℕ) : ℝ) *
                (2 * (((n + 1) ^ q : ℕ) : ℝ) + 1) * bandwidth C δ ((n + 1) ^ p) ^ dx =
                (2 * (((n + 1) ^ q : ℕ) : ℝ) + 1) * (massScale ((n + 1) ^ p))⁻¹ := by
              dsimp [massScale]
              field_simp
              <;> ring
            rw [heq]
            nlinarith [inv_nonneg.mpr hscale.le]
          · obtain ⟨M, hM, hMr⟩ := hmix
            have hpowTop : Tendsto (fun n : ℕ => (n + 1) ^ q) atTop atTop :=
              tendsto_atTop_mono (fun n => Nat.le_self_pow hq.ne' (n + 1)) (tendsto_add_atTop_nat 1)
            have hMevent := hpowTop.eventually hMr
            have hFarBase : Summable (fun n : ℕ => ((C ^ dx)⁻¹ ^ 2 * M) *
                (n + 1 : ℝ) ^ (2 * p * δ * dx - γ * q)) :=
              (hshiftedPSum _ (by linarith)).mul_left _
            apply Summable.of_norm_bounded_eventually hFarBase
            rw [Nat.cofinite_eq_atTop]
            filter_upwards [hMevent] with n hn
            have hα := halphaNonneg ((n + 1) ^ q)
            rw [abs_of_nonneg hα] at hn
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
              (massScale ((n + 1) ^ p))⁻¹ ^ 2 * (((n + 1) ^ p : ℕ) : ℝ) ^ 2 *
                MarkovChainCLT.alphaMixingCoef P S ((n + 1) ^ q))]
            apply (mul_le_mul_of_nonneg_left hn
              (by positivity : 0 ≤ (massScale ((n + 1) ^ p))⁻¹ ^ 2 * (((n + 1) ^ p : ℕ) : ℝ) ^ 2)).trans_eq
            have hkpow : ((((n + 1) ^ q : ℕ) : ℝ) ^ (-γ)) =
                (n + 1 : ℝ) ^ ((q : ℝ) * (-γ)) := by
              rw [show (((n + 1) ^ q : ℕ) : ℝ) = (n + 1 : ℝ) ^ (q : ℝ) by simp,
                ← Real.rpow_mul (hbase n).le]
            rw [show (massScale ((n + 1) ^ p))⁻¹ ^ 2 * (((n + 1) ^ p : ℕ) : ℝ) ^ 2 =
              ((((n + 1) ^ p : ℕ) : ℝ) * (massScale ((n + 1) ^ p))⁻¹) ^ 2 by ring,
              hident p n, mul_pow, hkpow]
            rw [← Real.rpow_mul_natCast (hbase n).le _ 2]
            have heq : (C ^ dx)⁻¹ ^ 2 * (n + 1 : ℝ) ^ (((p : ℝ) - p * (1 - δ * dx)) * 2) *
                (M * (n + 1 : ℝ) ^ ((q : ℝ) * (-γ))) =
                ((C ^ dx)⁻¹ ^ 2 * M) *
                  ((n + 1 : ℝ) ^ (((p : ℝ) - p * (1 - δ * dx)) * 2) *
                    (n + 1 : ℝ) ^ ((q : ℝ) * (-γ))) := by ring
            norm_num only [Nat.cast_ofNat] at *
            rw [heq, ← Real.rpow_add (hbase n)]
            congr 2
            ring
        have hmixLocalCounts : ∀ (p q : ℕ) (γ : ℝ), 0 < q →
            PolynomialMixingRate (MarkovChainCLT.alphaMixingCoef P S) γ →
            1 < (p : ℝ) * (1 - δ * dx) - q →
            1 < γ * q - 2 * p * δ * dx →
            ∀ x : EuclideanSpace ℝ (Fin dx),
            ∀ V : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            (∀ n, MeasurableSet (V n)) →
            (∀ n, V n ⊆ Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
            ∀ᵐ ω ∂P, Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
              (∑ i ∈ Finset.range ((n + 1) ^ p), (V n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * (μ (V n)).toReal))
              atTop (𝓝 0) := by
          intro p q γ hq hmix hnear hfar x V hV hVs
          obtain ⟨B, hB, hBall⟩ := hballMassBound
          obtain ⟨hs₁, hs₂⟩ := hmixMassSummable p q γ hq hmix hnear hfar
          apply hmixCountSubsequence (fun n => (n + 1) ^ p) (fun n => (n + 1) ^ q)
            (fun n => massScale ((n + 1) ^ p)) V
            (fun n => B * bandwidth C δ ((n + 1) ^ p) ^ dx) hV
          · intro n
            exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hVs n))).trans
              (hBall x _ ((hbandwidthPos _ (pow_pos (by omega) p)).le))
          · convert! hs₁.mul_left B using 1
            funext n
            ring
          · exact hs₂
        have hlocalCountSubsequence :
            ∀ x : EuclideanSpace ℝ (Fin dx),
            ∀ V : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
            (∀ n, MeasurableSet (V n)) →
            (∀ n, V n ⊆ Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
            ∀ᵐ ω ∂P, Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
              (∑ i ∈ Finset.range ((n + 1) ^ p), (V n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
              (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * (μ (V n)).toReal))
              atTop (𝓝 0) := by
          rcases hcases with ⟨hind, hprate⟩ | ⟨γ, q, hγ, hq, hmix, hnear, hfar⟩
          · exact hiidLocalCounts hind p hprate
          · exact hmixLocalCounts p q γ hq hmix hnear hfar
        have hquantize : ∀ (k : ℕ), 0 < k → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
            |v - (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
              (if (j : ℝ) + 1 ≤ (k : ℝ) * v then (1 : ℝ) else 0)| ≤ (k : ℝ)⁻¹ := by
          intro k hk v hv hv1
          have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
          let l : ℕ := ⌊(k : ℝ) * v⌋₊
          have hkv : 0 ≤ (k : ℝ) * v := mul_nonneg hkR.le hv
          have hlk : l ≤ k := by
            calc
              l ≤ ⌊(k : ℝ) * 1⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hv1 hkR.le)
              _ = k := by simp
          have hj : ∀ j : ℕ, ((j : ℝ) + 1 ≤ (k : ℝ) * v) ↔ j < l := by
            intro j
            rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hkv]
            norm_cast
          have hs : (Finset.range k).filter (fun j : ℕ => (j : ℝ) + 1 ≤ (k : ℝ) * v) = Finset.range l := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, hj]
            exact ⟨And.right, fun h => ⟨h.trans_le hlk, h⟩⟩
          have hsum : (∑ j ∈ Finset.range k, if (j : ℝ) + 1 ≤ (k : ℝ) * v then (1 : ℝ) else 0) = (l : ℝ) := by
            rw [← Finset.sum_filter, hs]
            simp
          rw [hsum]
          have hlo : (l : ℝ) ≤ (k : ℝ) * v := Nat.floor_le hkv
          have hhi : (k : ℝ) * v < (l : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [abs_le]
          constructor
          · have hh : (0 : ℝ) ≤ v - (k : ℝ)⁻¹ * l := by
              apply (mul_nonneg_iff_of_pos_left hkR).mp
              field_simp
              linarith
            exact (neg_nonpos.mpr (inv_nonneg.mpr hkR.le)).trans hh
          · apply (mul_le_mul_iff_right₀ hkR).mp
            field_simp
            linarith
        have harrayFromCounts : ∀ (m : ℕ → ℕ) (t : ℕ → ℝ)
            (U : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (B : ℝ),
            (∀ n, 0 < t n) → (∀ n, MeasurableSet (U n)) → 0 ≤ B →
            (∀ n, (t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal) ≤ B) →
            (∀ V : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
              (∀ n, MeasurableSet (V n)) → (∀ n, V n ⊆ U n) →
              ∀ᵐ ω ∂P, Tendsto (fun n => (t n)⁻¹ *
                (∑ i ∈ Finset.range (m n), (V n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
                (t n)⁻¹ * ((m n : ℝ) * (μ (V n)).toReal)) atTop (𝓝 0)) →
            ∀ F : ℕ → (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → ℝ,
            (∀ n, Measurable (F n)) → (∀ n p, 0 ≤ F n p ∧ F n p ≤ 1) →
            (∀ n, Function.support (F n) ⊆ U n) →
            ∀ᵐ ω ∂P, Tendsto (fun n => (t n)⁻¹ *
              (∑ i ∈ Finset.range (m n), F n (S i ω)) -
              (t n)⁻¹ * ((m n : ℝ) * ∫ p, F n p ∂μ)) atTop (𝓝 0) := by
          intro m t U B ht hU hB hmass hcount F hF hFb hFs
          let V : ℕ → ℕ → ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
            fun k j n => U n ∩ {p | (j : ℝ) + 1 ≤ (k : ℝ) * F n p}
          have hV : ∀ k j n, MeasurableSet (V k j n) := by
            intro k j n
            exact (hU n).inter (measurableSet_le measurable_const ((hF n).const_mul _))
          let Q : ℕ → ℕ → (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → ℝ :=
            fun k n p => (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (V k j n).indicator (fun _ => (1 : ℝ)) p
          have hQint : ∀ k n, Integrable (Q k n) μ := by
            intro k n
            exact (integrable_finsetSum _ (fun j hj => (integrable_const 1).indicator (hV k j n))).const_mul _
          have hFint : ∀ n, Integrable (F n) μ := by
            intro n
            apply Integrable.of_bound (hF n).aestronglyMeasurable 1
            exact Filter.Eventually.of_forall (fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hFb n p).1]
              exact (hFb n p).2)
          have hQclose : ∀ k, 0 < k → ∀ n p,
              |F n p - Q k n p| ≤ (k : ℝ)⁻¹ * (U n).indicator (fun _ => (1 : ℝ)) p := by
            intro k hk n p
            by_cases hp : p ∈ U n
            · simpa [Q, V, Set.indicator_apply, hp] using
                hquantize k hk (F n p) (hFb n p).1 (hFb n p).2
            · have hz : F n p = 0 := by
                by_contra hn
                exact hp (hFs n hn)
              simp [Q, V, hp, hz]
          have hQmean : ∀ k n, (∫ p, Q k n p ∂μ) =
              (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (μ (V k j n)).toReal := by
            intro k n
            rw [show Q k n = fun p => (k : ℝ)⁻¹ *
              ∑ j ∈ Finset.range k, (V k j n).indicator (fun _ => (1 : ℝ)) p from rfl]
            rw [integral_const_mul, integral_finsetSum _ (fun j hj =>
              (integrable_const 1).indicator (hV k j n))]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            exact integral_indicator_one (hV k j n)
          have hQemp : ∀ k n ω, (∑ i ∈ Finset.range (m n), Q k n (S i ω)) =
              (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (m n),
                (V k j n).indicator (fun _ => (1 : ℝ)) (S i ω) := by
            intro k n ω
            simp only [Q, Finset.mul_sum]
            rw [Finset.sum_comm]
          have hQlaw : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n => (t n)⁻¹ *
              (∑ i ∈ Finset.range (m n), Q k n (S i ω)) -
              (t n)⁻¹ * ((m n : ℝ) * ∫ p, Q k n p ∂μ)) atTop (𝓝 0) := by
            intro k
            have hj : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun n => (t n)⁻¹ *
                (∑ i ∈ Finset.range (m n), (V k j n).indicator (fun _ => (1 : ℝ)) (S i ω)) -
                (t n)⁻¹ * ((m n : ℝ) * (μ (V k j n)).toReal)) atTop (𝓝 0) := by
              intro j
              exact hcount (V k j) (hV k j) (fun n => Set.inter_subset_left)
            filter_upwards [ae_all_iff.mpr hj] with ω hω
            have hh := tendsto_finset_sum (Finset.range k) (fun j hj => hω j)
            simp only [Finset.sum_const_zero] at hh
            have hh' := hh.const_mul (k : ℝ)⁻¹
            simp only [mul_zero] at hh'
            convert hh' using 1
            funext n
            rw [hQemp, hQmean]
            simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
            congr 1
            · apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            · apply Finset.sum_congr rfl
              intro j hj
              ring
          have hUlaw := hcount U hU (fun n => Set.Subset.rfl)
          filter_upwards [hUlaw, ae_all_iff.mpr hQlaw] with ω hωU hωQ
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < 2 * (2 * B + 1)))
          have hkR : 0 < (k + 1 : ℝ) := by positivity
          have hsmall : (k + 1 : ℝ)⁻¹ * (2 * B + 1) < ε / 2 := by
            simp only [one_div] at hk
            have hmul := mul_lt_mul_of_pos_right hk (by positivity : 0 < 2 * B + 1)
            have heq : ε / (2 * (2 * B + 1)) * (2 * B + 1) = ε / 2 := by field_simp
            rw [heq] at hmul
            exact hmul
          have hUevent := Metric.tendsto_nhds.mp hωU 1 zero_lt_one
          have hQevent := Metric.tendsto_nhds.mp (hωQ (k + 1)) (ε / 2) (half_pos hε)
          filter_upwards [hUevent, hQevent] with n hnU hnQ
          have hcountB : (t n)⁻¹ *
              (∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω)) ≤ B + 1 := by
            rw [Real.dist_eq, sub_zero] at hnU
            have hh := (abs_lt.mp hnU).2
            linarith [hmass n]
          have hsumbound : |(∑ i ∈ Finset.range (m n), F n (S i ω)) -
              (∑ i ∈ Finset.range (m n), Q (k + 1) n (S i ω))| ≤
              (k + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (m n),
                (U n).indicator (fun _ => (1 : ℝ)) (S i ω) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun i hi => by
                simpa only [Nat.cast_add, Nat.cast_one] using hQclose (k + 1) (by omega) n (S i ω)))
          have hintbound : |(∫ p, F n p ∂μ) - (∫ p, Q (k + 1) n p ∂μ)| ≤
              (k + 1 : ℝ)⁻¹ * (μ (U n)).toReal := by
            rw [← integral_sub (hFint n) (hQint (k + 1) n)]
            have hh := norm_integral_le_of_norm_le (μ := μ) (f := fun p => F n p - Q (k + 1) n p)
              (((integrable_const 1).indicator (hU n)).const_mul (k + 1 : ℝ)⁻¹)
              (Filter.Eventually.of_forall (fun p => by
                simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using hQclose (k + 1) (by omega) n p))
            rw [integral_const_mul] at hh
            have hInd : (∫ p, (U n).indicator (fun _ => (1 : ℝ)) p ∂μ) = (μ (U n)).toReal :=
              integral_indicator_one (hU n)
            rw [hInd] at hh
            simpa only [Real.norm_eq_abs] using hh
          let A : ℝ := (t n)⁻¹ * (∑ i ∈ Finset.range (m n), F n (S i ω)) -
            (t n)⁻¹ * ((m n : ℝ) * ∫ p, F n p ∂μ)
          let D : ℝ := (t n)⁻¹ * (∑ i ∈ Finset.range (m n), Q (k + 1) n (S i ω)) -
            (t n)⁻¹ * ((m n : ℝ) * ∫ p, Q (k + 1) n p ∂μ)
          have herror : |A - D| ≤ (k + 1 : ℝ)⁻¹ * (2 * B + 1) := by
            have heq : A - D = (t n)⁻¹ *
                ((∑ i ∈ Finset.range (m n), F n (S i ω)) -
                  (∑ i ∈ Finset.range (m n), Q (k + 1) n (S i ω))) -
                ((t n)⁻¹ * (m n : ℝ)) *
                  ((∫ p, F n p ∂μ) - (∫ p, Q (k + 1) n p ∂μ)) := by dsimp [A, D]; ring
            rw [heq]
            calc
              _ ≤ |(t n)⁻¹ * ((∑ i ∈ Finset.range (m n), F n (S i ω)) -
                    (∑ i ∈ Finset.range (m n), Q (k + 1) n (S i ω)))| +
                  |((t n)⁻¹ * (m n : ℝ)) *
                    ((∫ p, F n p ∂μ) - (∫ p, Q (k + 1) n p ∂μ))| := abs_sub _ _
              _ = (t n)⁻¹ * |(∑ i ∈ Finset.range (m n), F n (S i ω)) -
                    (∑ i ∈ Finset.range (m n), Q (k + 1) n (S i ω))| +
                  ((t n)⁻¹ * (m n : ℝ)) *
                    |(∫ p, F n p ∂μ) - (∫ p, Q (k + 1) n p ∂μ)| := by
                rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (ht n)),
                  abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (ht n).le) (Nat.cast_nonneg _))]
              _ ≤ (k + 1 : ℝ)⁻¹ * ((t n)⁻¹ *
                    (∑ i ∈ Finset.range (m n), (U n).indicator (fun _ => (1 : ℝ)) (S i ω))) +
                  (k + 1 : ℝ)⁻¹ * ((t n)⁻¹ * ((m n : ℝ) * (μ (U n)).toReal)) := by
                have h₁ := mul_le_mul_of_nonneg_left hsumbound (inv_nonneg.mpr (ht n).le)
                have h₂ := mul_le_mul_of_nonneg_left hintbound
                  (mul_nonneg (inv_nonneg.mpr (ht n).le) (Nat.cast_nonneg (m n)))
                nlinarith only [h₁, h₂]
              _ ≤ (k + 1 : ℝ)⁻¹ * (B + 1) + (k + 1 : ℝ)⁻¹ * B :=
                add_le_add (mul_le_mul_of_nonneg_left hcountB (inv_nonneg.mpr hkR.le))
                  (mul_le_mul_of_nonneg_left (hmass n) (inv_nonneg.mpr hkR.le))
              _ = _ := by ring
          rw [Real.dist_eq, sub_zero] at hnQ ⊢
          change |A| < ε
          have hD : |D| < ε / 2 := hnQ
          have htri := abs_sub_le A D 0
          simp only [sub_zero] at htri
          linarith
        have harrayLocalSubsequence :
            ∀ F : ℕ → EuclideanSpace ℝ (Fin dx) →
              (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → ℝ,
            (∀ n, Measurable (Function.uncurry (F n))) →
            (∀ n x q, 0 ≤ F n x q ∧ F n x q ≤ 1) →
            (∀ n x, Function.support (F n x) ⊆
              Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
            ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
              (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) -
              (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * ∫ q, F n x q ∂μ))
              atTop (𝓝 0) := by
          have hcounts := hlocalCountSubsequence
          obtain ⟨B, hB, hBall⟩ := hballMassBound
          intro F hFmeas hFbound hFsupp
          have heach : ∀ x : EuclideanSpace ℝ (Fin dx), ∀ᵐ ω ∂P,
              Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
                (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) -
                (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * ∫ q, F n x q ∂μ))
                atTop (𝓝 0) := by
            intro x
            let U : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
              fun n => Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))
            have ht : ∀ n, 0 < massScale ((n + 1) ^ p) := by
              intro n
              exact mul_pos (by exact_mod_cast (pow_pos (by omega : 0 < n + 1) p))
                (pow_pos (hbandwidthPos _ (pow_pos (by omega) p)) _)
            apply harrayFromCounts (fun n => (n + 1) ^ p)
              (fun n => massScale ((n + 1) ^ p)) U B ht
              (fun n => Metric.isClosed_closedBall.measurableSet.preimage measurable_fst) hB.le
            · intro n
              have hN : 0 < (n + 1) ^ p := pow_pos (by omega) p
              have hNR : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by exact_mod_cast hN
              have hb := hbandwidthPos _ hN
              have hBnd := hBall x (bandwidth C δ ((n + 1) ^ p)) hb.le
              have hmBnd := mul_le_mul_of_nonneg_left hBnd hNR.le
              have hh := mul_le_mul_of_nonneg_left hmBnd (inv_nonneg.mpr (ht n).le)
              apply hh.trans_eq
              dsimp [massScale]
              field_simp
              <;> ring
            · intro V hV hVU
              exact hcounts x V hV hVU
            · intro n
              exact (hFmeas n).comp (measurable_const.prodMk measurable_id)
            · exact fun n q => hFbound n x q
            · exact fun n => hFsupp n x
          apply (Measure.ae_ae_comm ?_).mpr (Filter.Eventually.of_forall heach)
          apply measurableSet_tendsto_fun _ measurable_const
          intro n
          apply Measurable.sub
          · apply Measurable.const_mul
            apply Finset.measurable_sum
            intro i hi
            exact (hFmeas n).comp (measurable_snd.prodMk ((hS_meas i).comp measurable_fst))
          · apply Measurable.const_mul
            apply Measurable.const_mul
            exact ((hFmeas n).stronglyMeasurable.integral_prod_right').measurable.comp measurable_snd
        have hboundedLocalSubsequence :
            ∀ F : ℕ → EuclideanSpace ℝ (Fin dx) →
              (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → ℝ,
            ∀ g : ℝ, 0 ≤ g →
            (∀ n, Measurable (Function.uncurry (F n))) →
            (∀ n x q, |F n x q| ≤ g) →
            (∀ n x, Function.support (F n x) ⊆
              Prod.fst ⁻¹' Metric.closedBall x (bandwidth C δ ((n + 1) ^ p))) →
            ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
              (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) -
              (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * ∫ q, F n x q ∂μ))
              atTop (𝓝 0) := by
          have harrays := harrayLocalSubsequence
          intro F g hg hF hFb hFs
          let Gp := fun n x q => max (F n x q) 0 / (g + 1)
          let Gm := fun n x q => max (-F n x q) 0 / (g + 1)
          have hg1 : 0 < g + 1 := by positivity
          have hGpMeas : ∀ n, Measurable (Function.uncurry (Gp n)) := by
            intro n
            exact ((hF n).max measurable_const).div_const _
          have hGmMeas : ∀ n, Measurable (Function.uncurry (Gm n)) := by
            intro n
            exact ((hF n).neg.max measurable_const).div_const _
          have hGpBound : ∀ n x q, 0 ≤ Gp n x q ∧ Gp n x q ≤ 1 := by
            intro n x q
            refine ⟨div_nonneg (le_max_right _ _) hg1.le, (div_le_one hg1).mpr ?_⟩
            exact max_le ((le_abs_self _).trans ((hFb n x q).trans (by linarith))) (by positivity)
          have hGmBound : ∀ n x q, 0 ≤ Gm n x q ∧ Gm n x q ≤ 1 := by
            intro n x q
            refine ⟨div_nonneg (le_max_right _ _) hg1.le, (div_le_one hg1).mpr ?_⟩
            exact max_le ((neg_le_abs _).trans ((hFb n x q).trans (by linarith))) (by positivity)
          have hGpSupp : ∀ n x, Function.support (Gp n x) ⊆ Function.support (F n x) := by
            intro n x q hq
            by_contra h
            apply hq
            simp only [Function.mem_support, ne_eq, not_not] at h
            simp [Gp, h]
          have hGmSupp : ∀ n x, Function.support (Gm n x) ⊆ Function.support (F n x) := by
            intro n x q hq
            by_contra h
            apply hq
            simp only [Function.mem_support, ne_eq, not_not] at h
            simp [Gm, h]
          have hplus := harrays Gp hGpMeas hGpBound (fun n x => (hGpSupp n x).trans (hFs n x))
          have hminus := harrays Gm hGmMeas hGmBound (fun n x => (hGmSupp n x).trans (hFs n x))
          have hidentity : ∀ n x q, F n x q = (g + 1) * (Gp n x q - Gm n x q) := by
            intro n x q
            dsimp [Gp, Gm]
            by_cases hpos : 0 ≤ F n x q
            · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]
              field_simp
              <;> ring
            · rw [max_eq_right (le_of_not_ge hpos), max_eq_left (neg_nonneg.mpr (le_of_not_ge hpos))]
              field_simp
              <;> ring
          have hGi : ∀ n x, Integrable (Gp n x) μ ∧ Integrable (Gm n x) μ := by
            intro n x
            constructor
            · apply Integrable.of_bound ((hGpMeas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
              exact Filter.Eventually.of_forall (fun q => by
                change ‖Gp n x q‖ ≤ 1
                rw [Real.norm_eq_abs, abs_of_nonneg (hGpBound n x q).1]
                exact (hGpBound n x q).2)
            · apply Integrable.of_bound ((hGmMeas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
              exact Filter.Eventually.of_forall (fun q => by
                change ‖Gm n x q‖ ≤ 1
                rw [Real.norm_eq_abs, abs_of_nonneg (hGmBound n x q).1]
                exact (hGmBound n x q).2)
          filter_upwards [hplus, hminus] with ω hωp hωm
          filter_upwards [hωp, hωm] with x hxp hxm
          have hh := (hxp.sub hxm).const_mul (g + 1)
          simp only [sub_self, mul_zero] at hh
          apply hh.congr'
          apply Filter.Eventually.of_forall
          intro n
          have hmean : (∫ q, F n x q ∂μ) = (g + 1) *
              ((∫ q, Gp n x q ∂μ) - (∫ q, Gm n x q ∂μ)) := by
            calc
              _ = ∫ q, (g + 1) * (Gp n x q - Gm n x q) ∂μ :=
                integral_congr_ae (Filter.Eventually.of_forall (hidentity n x))
              _ = _ := by rw [integral_const_mul, integral_sub (hGi n x).1 (hGi n x).2]
          have hsample : (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) =
              (g + 1) * ((∑ i ∈ Finset.range ((n + 1) ^ p), Gp n x (S i ω)) -
                (∑ i ∈ Finset.range ((n + 1) ^ p), Gm n x (S i ω))) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i hi => by rw [hidentity]; ring)
          change (g + 1) * ((_ - _) - (_ - _)) =
            (massScale ((n + 1) ^ p))⁻¹ * (∑ i ∈ Finset.range ((n + 1) ^ p), F n x (S i ω)) -
            (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) * ∫ q, F n x q ∂μ)
          rw [hmean, hsample]
          ring
        exact hboundedLocalSubsequence
      have hprofileCenteredSubsequence :
          ∀ ψ : EuclideanSpace ℝ (Fin dx) → ℝ,
          Measurable ψ → Function.support ψ ⊆ Metric.closedBall 0 1 →
          (∀ u, |ψ u| ≤ 1) →
          ∀ (H : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ) (g : ℝ),
          0 ≤ g → Measurable H → (∀ q, |H q| ≤ g) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
            (∑ i ∈ Finset.range ((n + 1) ^ p),
              ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • ((S i ω).1 - x)) * H (S i ω)) -
            (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) *
              ∫ q, ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (q.1 - x)) * H q ∂μ))
            atTop (𝓝 0) := by
        have hbounded := hgeneralLocal C hC
        intro ψ hψmeas hψsupp hψbound H g hg hH hHb
        apply hbounded (fun n x q => ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (q.1 - x)) * H q) g hg
        · intro n
          exact (hψmeas.comp (by fun_prop)).mul (hH.comp measurable_snd)
        · intro n x q
          rw [abs_mul]
          exact (mul_le_mul (hψbound _) (hHb q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · intro n x q hq
          have hb := hbandwidthPos ((n + 1) ^ p) (pow_pos (by omega) p)
          have hψq : ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (q.1 - x)) ≠ 0 := by
            exact (mul_ne_zero_iff.mp hq).1
          have hh := hψsupp hψq
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hb)] at hh
          rw [← div_eq_inv_mul] at hh
          have hh' := (div_le_iff₀ hb).mp hh
          simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, one_mul] using hh'
      have hboundedResponseRepresentative : ∀ (h : EuclideanSpace ℝ (Fin dy) → ℝ) (g : ℝ),
          (∀ y ∈ Ys, |h y| ≤ g) → Integrable (fun q => h q.2) μ →
          ∃ H : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
            Measurable H ∧ (∀ q, |H q| ≤ g) ∧ H =ᵐ[μ] (fun q => h q.2) := by
        intro h g hbound hint
        obtain ⟨q0, hq0⟩ := hYs.exists
        have hg : 0 ≤ g := (abs_nonneg _).trans (hbound q0.2 hq0)
        let H0 := hint.aestronglyMeasurable.mk (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => h q.2)
        have hH0 : Measurable H0 := hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        let H := fun q => max (-g) (min g (H0 q))
        refine ⟨H, measurable_const.max (measurable_const.min hH0), ?_, ?_⟩
        · intro q
          apply abs_le.mpr
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        · filter_upwards [hint.aestronglyMeasurable.ae_eq_mk, hYs] with q heq hq
          have hb := abs_le.mp (hbound q.2 hq)
          dsimp [H, H0]
          rw [← heq, min_eq_right hb.2, max_eq_right hb.1]
      have hprofileScaleControl : ∀ ψ : EuclideanSpace ℝ (Fin dx) → ℝ,
          ContinuousOn ψ (Metric.closedBall 0 1) → ∀ ε > 0, ∃ η > 0,
          ∀ (r s : ℝ) (u : EuclideanSpace ℝ (Fin dx)),
          0 < r → r ≤ s → s / r - 1 < η → ‖u‖ ≤ r →
          |ψ (r⁻¹ • u) - ψ (s⁻¹ • u)| < ε := by
        intro ψ hψ ε hε
        have hUC := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1).uniformContinuousOn_of_continuous hψ
        obtain ⟨η, hη, hηψ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
        refine ⟨η, hη, ?_⟩
        intro r s u hr hrs hratio hu
        have hs : 0 < s := hr.trans_le hrs
        have hmemr : r⁻¹ • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)]
          rw [← div_eq_inv_mul]
          exact (div_le_one hr).mpr hu
        have hmems : s⁻¹ • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hs)]
          rw [← div_eq_inv_mul]
          exact (div_le_one hs).mpr (hu.trans hrs)
        have hinv : 0 ≤ r⁻¹ - s⁻¹ := by
          have hh := one_div_le_one_div_of_le hr hrs
          simpa only [one_div, sub_nonneg] using hh
        have hdist : dist (r⁻¹ • u) (s⁻¹ • u) < η := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
          calc
            _ ≤ (r⁻¹ - s⁻¹) * s := mul_le_mul_of_nonneg_left (hu.trans hrs) hinv
            _ = s / r - 1 := by field_simp <;> ring
            _ < η := hratio
        simpa only [Real.dist_eq] using hηψ _ hmemr _ hmems hdist
      have hprofilePopulation : ∀ (ψ F : EuclideanSpace ℝ (Fin dx) → ℝ),
          Measurable ψ → Integrable ψ volume →
          Function.support ψ ⊆ Metric.closedBall 0 1 → (∀ u, |ψ u| ≤ 1) →
          Integrable F volume → ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin dx))),
          Tendsto (fun N => (bandwidth C δ N ^ dx)⁻¹ *
            ∫ u, ψ ((bandwidth C δ N)⁻¹ • (u - x)) * F u)
            atTop (𝓝 (F x * ∫ u, ψ u)) := by
        intro ψ F hψmeas hψint hψsupp hψbound hF
        let V : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1)).toReal
        have hVpos : 0 < V := by
          apply ENNReal.toReal_pos _ (isCompact_closedBall _ _).measure_ne_top
          exact (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume
            (Metric.nonempty_ball.mpr zero_lt_one)) (measure_mono Metric.ball_subset_closedBall)).ne'
        have hLeb := (Besicovitch.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin dx)))).ae_tendsto_average_norm_sub
          hF.locallyIntegrable
        filter_upwards [hLeb] with x hx
        have hmean : Tendsto (fun N => ⨍ u in Metric.closedBall x (bandwidth C δ N),
            ‖F u - F x‖) atTop (𝓝 0) :=
          hx.comp ((Besicovitch.tendsto_filterAt volume x).comp hbandwidthGT)
        have hlim := hmean.const_mul V
        simp only [mul_zero] at hlim
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall (fun N => norm_nonneg _)) ?_ hlim
        filter_upwards [eventually_gt_atTop 0] with N hN
        let r : ℝ := bandwidth C δ N
        have hr : 0 < r := hbandwidthPos N hN
        have hrpow : r ^ dx ≠ 0 := (pow_pos hr _).ne'
        have hgmeas : Measurable (fun u : EuclideanSpace ℝ (Fin dx) => ψ (r⁻¹ • (u - x))) :=
          hψmeas.comp (by fun_prop)
        have hgint : Integrable (fun u : EuclideanSpace ℝ (Fin dx) => ψ (r⁻¹ • (u - x))) volume :=
          (hψint.comp_smul (inv_ne_zero hr.ne')).comp_sub_right x
        have hgFint : Integrable (fun u : EuclideanSpace ℝ (Fin dx) => ψ (r⁻¹ • (u - x)) * F u) volume :=
          hF.bdd_mul hgmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall (fun u => by simpa only [Real.norm_eq_abs] using hψbound _))
        have hgscale : (∫ u : EuclideanSpace ℝ (Fin dx), ψ (r⁻¹ • (u - x))) =
            r ^ dx * ∫ u, ψ u := by
          rw [integral_sub_right_eq_self (fun u => ψ (r⁻¹ • u)) x,
            Measure.integral_comp_inv_smul_of_nonneg volume ψ hr.le]
          simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
        have hgsupp : Function.support (fun u : EuclideanSpace ℝ (Fin dx) => ψ (r⁻¹ • (u - x))) ⊆
            Metric.closedBall x r := by
          intro u hu
          have hh := hψsupp hu
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)] at hh
          rw [← div_eq_inv_mul] at hh
          have hh' := (div_le_iff₀ hr).mp hh
          simpa only [Metric.mem_closedBall, dist_eq_norm, one_mul] using hh'
        have heq : (r ^ dx)⁻¹ * (∫ u, ψ (r⁻¹ • (u - x)) * F u) - F x * (∫ u, ψ u) =
            (r ^ dx)⁻¹ * ∫ u, ψ (r⁻¹ • (u - x)) * (F u - F x) := by
          simp_rw [mul_sub]
          rw [integral_sub hgFint (hgint.mul_const (F x)), integral_mul_const, hgscale]
          field_simp
          <;> ring
        have hdiffint : IntegrableOn (fun u => ‖F u - F x‖) (Metric.closedBall x r) volume :=
          (hF.integrableOn.sub (integrableOn_const (isCompact_closedBall x r).measure_ne_top)).norm
        have hbound : ‖∫ u : EuclideanSpace ℝ (Fin dx), ψ (r⁻¹ • (u - x)) * (F u - F x)‖ ≤
            ∫ u in Metric.closedBall x r, ‖F u - F x‖ := by
          rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
          apply norm_integral_le_of_norm_le
            (hdiffint.integrable_indicator Metric.isClosed_closedBall.measurableSet)
          apply Filter.Eventually.of_forall
          intro u
          by_cases hu : u ∈ Metric.closedBall x r
          · rw [Set.indicator_of_mem hu, norm_mul, Real.norm_eq_abs (ψ _)]
            exact (mul_le_mul_of_nonneg_right (hψbound _) (norm_nonneg _)).trans_eq (one_mul _)
          · have hz : ψ (r⁻¹ • (u - x)) = 0 := by
              by_contra hn
              exact hu (hgsupp hn)
            simp only [hz, zero_mul, norm_zero, Set.indicator_of_notMem hu, le_rfl]
        have hvol : (volume (Metric.closedBall x r)).toReal = r ^ dx * V := by
          simpa only [measureReal_def, finrank_euclideanSpace, Fintype.card_fin, V] using
            Measure.addHaar_real_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin dx))) x hr.le
        change ‖(r ^ dx)⁻¹ * (∫ u, ψ (r⁻¹ • (u - x)) * F u) - F x * (∫ u, ψ u)‖ ≤
          V * (⨍ u in Metric.closedBall x r, ‖F u - F x‖)
        rw [heq, norm_mul, Real.norm_eq_abs ((r ^ dx)⁻¹), abs_of_pos (inv_pos.mpr (pow_pos hr _))]
        calc
          _ ≤ (r ^ dx)⁻¹ * (∫ u in Metric.closedBall x r, ‖F u - F x‖) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (pow_nonneg hr.le _))
          _ = V * (⨍ u in Metric.closedBall x r, ‖F u - F x‖) := by
            rw [setAverage_eq]
            simp only [measureReal_def, smul_eq_mul]
            rw [hvol]
            field_simp
      have hkernelIntegralPos : 0 < ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u := by
        apply (integral_pos_iff_support_of_nonneg (hkernelNonneg K) (hkernelIntegrable K)).mpr
        have hs : Metric.ball (0 : EuclideanSpace ℝ (Fin dx)) 1 ⊆ Function.support (kernel K) := by
          intro u hu
          exact (hkernelPositive K u (by simpa only [Metric.mem_ball, dist_zero_right] using hu)).ne'
        exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
          (measure_mono hs)
      obtain ⟨density, hdensityMeas, hdensityNonneg, hdensityEq, hdensitySmooth,
        densityLower, densityUpper, hdensityLower, hdensityBounds⟩ := hdensity
      have hdensityPositive : ∀ᵐ x ∂(μ.map Prod.fst), 0 < density x := by
        filter_upwards [Measure.support_mem_ae (μ := μ.map Prod.fst)] with x hx
        exact hdensityLower.trans_le (hdensityBounds x hx).1
      have hprofileResponsePopulation : ∀ (ψ : EuclideanSpace ℝ (Fin dx) → ℝ),
          Measurable ψ → Integrable ψ volume →
          Function.support ψ ⊆ Metric.closedBall 0 1 → (∀ u, |ψ u| ≤ 1) →
          ∀ h : EuclideanSpace ℝ (Fin dy) → ℝ, Integrable (fun p => h p.2) μ →
          ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => (bandwidth C δ N ^ dx)⁻¹ *
              ∫ p, ψ ((bandwidth C δ N)⁻¹ • (p.1 - x)) * h p.2 ∂μ)
              atTop (𝓝 ((density x * ∫ u, ψ u) * ∫ y, h y ∂μ.condKernel x)) := by
        intro ψ hψmeas hψint hψsupp hψbound h hint
        let m : EuclideanSpace ℝ (Fin dx) → ℝ := fun x => ∫ y, h y ∂μ.condKernel x
        have hm : Integrable m (μ.map Prod.fst) := hint.integral_condKernel
        have hG : Integrable (fun x => density x * m x) volume := by
          rw [hdensityEq] at hm
          have hh := (integrable_withDensity_iff_integrable_smul'
            (hdensityMeas.ennreal_ofReal) (Filter.Eventually.of_forall
              (fun x => ENNReal.ofReal_lt_top))).mp hm
          simpa only [ENNReal.toReal_ofReal (hdensityNonneg _), smul_eq_mul] using hh
        have hpop := hprofilePopulation ψ (fun x => density x * m x)
          hψmeas hψint hψsupp hψbound hG
        have hac : μ.map Prod.fst ≪ (volume : Measure (EuclideanSpace ℝ (Fin dx))) := by
          rw [hdensityEq]
          exact withDensity_absolutelyContinuous volume _
        filter_upwards [hac.ae_le hpop] with x hx
        have heq : ∀ N, (∫ p, ψ ((bandwidth C δ N)⁻¹ • (p.1 - x)) * h p.2 ∂μ) =
            ∫ u, ψ ((bandwidth C δ N)⁻¹ • (u - x)) * (density u * m u) := by
          intro N
          have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
              ψ ((bandwidth C δ N)⁻¹ • (p.1 - x))) :=
            hψmeas.comp (by fun_prop)
          have hi : Integrable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
              ψ ((bandwidth C δ N)⁻¹ • (p.1 - x)) * h p.2) μ :=
            hint.bdd_mul hmeas.aestronglyMeasurable (Filter.Eventually.of_forall
              (fun p => by simpa only [Real.norm_eq_abs] using hψbound _))
          rw [← Measure.integral_condKernel hi]
          simp_rw [integral_const_mul]
          change (∫ u, ψ ((bandwidth C δ N)⁻¹ • (u - x)) * m u ∂(μ.map Prod.fst)) = _
          rw [hdensityEq, integral_withDensity_eq_integral_toReal_smul
            hdensityMeas.ennreal_ofReal (Filter.Eventually.of_forall (fun u => ENNReal.ofReal_lt_top))]
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro u
          simp only [ENNReal.toReal_ofReal (hdensityNonneg _), smul_eq_mul]
          ring
        simp only [heq]
        convert hx using 1
        congr 1
        dsimp [m]
        ring
      have hprofileStrongLaw : ∀ (ψ : EuclideanSpace ℝ (Fin dx) → ℝ),
          Measurable ψ → ContinuousOn ψ (Metric.closedBall 0 1) →
          Function.support ψ ⊆ Metric.closedBall 0 1 → (∀ u, |ψ u| ≤ 1) →
          ∀ (h : EuclideanSpace ℝ (Fin dy) → ℝ) (g : ℝ),
          (∀ y ∈ Ys, |h y| ≤ g) → Integrable (fun p => h p.2) μ →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => (massScale N)⁻¹ *
              ∑ i ∈ Finset.range N,
                ψ ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) * h (S i ω).2)
              atTop (𝓝 ((density x * ∫ u, ψ u) * ∫ y, h y ∂μ.condKernel x)) := by
        intro ψ hψmeas hψcont hψsupp hψbound h g hbounded hint
        have hψint : Integrable ψ volume :=
          (integrableOn_iff_integrable_of_support_subset hψsupp).mp
            (hψcont.integrableOn_compact (isCompact_closedBall 0 1))
        have hpopulation := hprofileResponsePopulation ψ hψmeas hψint hψsupp hψbound h hint
        have hnoise : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => (massScale N)⁻¹ *
              (∑ i ∈ Finset.range N, ψ ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) * h (S i ω).2) -
              (bandwidth C δ N ^ dx)⁻¹ *
                ∫ p, ψ ((bandwidth C δ N)⁻¹ • (p.1 - x)) * h p.2 ∂μ)
              atTop (𝓝 0) := by
          obtain ⟨H, hHmeas, hHbound, hHeq⟩ := hboundedResponseRepresentative h g hbounded hint
          obtain ⟨q0, hq0⟩ := hYs.exists
          have hg : 0 ≤ g := (abs_nonneg _).trans (hbounded q0.2 hq0)
          have hsubsequence := hprofileCenteredSubsequence
          have hsubH := hsubsequence ψ hψmeas hψsupp hψbound H g hg hHmeas hHbound
          have hsampleH : ∀ᵐ ω ∂P, ∀ i, H (S i ω) = h (S i ω).2 := by
            apply ae_all_iff.mpr
            intro i
            have hi : ∀ᵐ q ∂(P.map (S i)), H q = h q.2 := by
              rw [hS_law i]
              exact hHeq
            exact ae_of_ae_map (hS_meas i).aemeasurable hi
          have hsubOriginal : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
              Tendsto (fun n => (massScale ((n + 1) ^ p))⁻¹ *
                (∑ i ∈ Finset.range ((n + 1) ^ p),
                  ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • ((S i ω).1 - x)) * h (S i ω).2) -
                (massScale ((n + 1) ^ p))⁻¹ * ((((n + 1) ^ p : ℕ) : ℝ) *
                  ∫ q, ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • (q.1 - x)) * h q.2 ∂μ))
                atTop (𝓝 0) := by
            filter_upwards [hsubH, hsampleH] with ω hω hωeq
            filter_upwards [hω] with x hx
            have hsum : ∀ N, (∑ i ∈ Finset.range N,
                ψ ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) * H (S i ω)) =
                ∑ i ∈ Finset.range N,
                  ψ ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) * h (S i ω).2 := by
              intro N
              exact Finset.sum_congr rfl (fun i hi => by rw [hωeq i])
            have hmean : ∀ N, (∫ q, ψ ((bandwidth C δ N)⁻¹ • (q.1 - x)) * H q ∂μ) =
                ∫ q, ψ ((bandwidth C δ N)⁻¹ • (q.1 - x)) * h q.2 ∂μ := by
              intro N
              apply integral_congr_ae
              filter_upwards [hHeq] with q hq
              rw [hq]
            simpa only [hsum, hmean] using hx
          have hδd : δ * dx < 1 := by
            have h := (lt_div_iff₀ hdxR).mp hδupper
            linarith
          have hmtend : Tendsto (fun n : ℕ => (n + 1) ^ p) atTop atTop :=
            tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (Nat.le_self_pow hp.ne' (n + 1)))
              tendsto_id
          set C' : ℝ := C * ((2 : ℝ) ^ p) ^ δ with hC'def
          have hC' : 0 < C' := by positivity
          have hradius : ∀ n : ℕ, bandwidth C δ (n ^ p) ≤ bandwidth C' δ ((n + 1) ^ p) := by
            intro n
            have hbpos : 0 < bandwidth C' δ ((n + 1) ^ p) :=
              mul_pos hC' (Real.rpow_pos_of_pos (by exact_mod_cast pow_pos (Nat.succ_pos n) p) _)
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              have h0 : bandwidth C δ (0 ^ p) = 0 := by
                simp only [bandwidth, zero_pow hp.ne', Nat.cast_zero]
                rw [Real.zero_rpow (neg_ne_zero.mpr hδ.ne'), mul_zero]
              rw [h0]
              exact hbpos.le
            · have ha : (0 : ℝ) < ((n ^ p : ℕ) : ℝ) := by exact_mod_cast pow_pos hn p
              have hb : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by
                exact_mod_cast pow_pos (Nat.succ_pos n) p
              have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
              have hle : (((n + 1) ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ ((n ^ p : ℕ) : ℝ) := by
                rw [div_le_iff₀ h2p]
                have h' : (n + 1) ^ p ≤ n ^ p * 2 ^ p := by
                  rw [← mul_pow]
                  exact Nat.pow_le_pow_left (by omega) p
                exact_mod_cast h'
              have hrp := Real.rpow_le_rpow_of_nonpos (div_pos hb h2p) hle (neg_nonpos.mpr hδ.le)
              rw [Real.div_rpow hb.le h2p.le, Real.rpow_neg h2p.le, div_inv_eq_mul] at hrp
              show C * ((n ^ p : ℕ) : ℝ) ^ (-δ) ≤ C * ((2 : ℝ) ^ p) ^ δ * (((n + 1) ^ p : ℕ) : ℝ) ^ (-δ)
              calc C * ((n ^ p : ℕ) : ℝ) ^ (-δ) ≤
                    C * ((((n + 1) ^ p : ℕ) : ℝ) ^ (-δ) * ((2 : ℝ) ^ p) ^ δ) :=
                  mul_le_mul_of_nonneg_left hrp hC.le
                _ = _ := by ring
          have hballMeas : ∀ r : ℕ → ℝ, ∀ n, Measurable (Function.uncurry
              (fun (x : EuclideanSpace ℝ (Fin dx))
                (q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) =>
                if ‖q.1 - x‖ ≤ r n then (1 : ℝ) else 0)) := by
            intro r n
            show Measurable (fun z : EuclideanSpace ℝ (Fin dx) ×
                (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) =>
              if ‖z.2.1 - z.1‖ ≤ r n then (1 : ℝ) else 0)
            exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
              measurable_const measurable_const
          have hballBound : ∀ r : ℕ → ℝ, ∀ n (x : EuclideanSpace ℝ (Fin dx))
              (q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
              |(if ‖q.1 - x‖ ≤ r n then (1 : ℝ) else 0)| ≤ 1 := by
            intro r n x q
            split_ifs <;> norm_num
          have hballSupp : ∀ (r R : ℝ), r ≤ R → ∀ x : EuclideanSpace ℝ (Fin dx),
              Function.support (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
                if ‖q.1 - x‖ ≤ r then (1 : ℝ) else 0) ⊆ Prod.fst ⁻¹' Metric.closedBall x R := by
            intro r R hrR x q hq
            have hq' : ‖q.1 - x‖ ≤ r := by
              by_contra hc
              exact hq (if_neg hc)
            simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
            linarith
          have hbwanti : ∀ n : ℕ, bandwidth C δ ((n + 1 + 1) ^ p) ≤ bandwidth C δ ((n + 1) ^ p) := by
            intro n
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
              (by exact_mod_cast pow_pos (Nat.succ_pos n) p)
              (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) p) (neg_nonpos.mpr hδ.le)) hC.le
          have hH2 := hgeneralLocal C hC
            (fun n x q => if ‖q.1 - x‖ ≤ bandwidth C δ ((n + 1) ^ p) then (1 : ℝ) else 0) 1 zero_le_one
            (hballMeas (fun n => bandwidth C δ ((n + 1) ^ p)))
            (hballBound (fun n => bandwidth C δ ((n + 1) ^ p)))
            (fun n x => hballSupp _ _ le_rfl x)
          have hH3 := hgeneralLocal C hC
            (fun n x q => if ‖q.1 - x‖ ≤ bandwidth C δ ((n + 1 + 1) ^ p) then (1 : ℝ) else 0) 1
            zero_le_one
            (hballMeas (fun n => bandwidth C δ ((n + 1 + 1) ^ p)))
            (hballBound (fun n => bandwidth C δ ((n + 1 + 1) ^ p)))
            (fun n x => hballSupp _ _ (hbwanti n) x)
          have hH4 := hgeneralLocal C' hC'
            (fun n x q => if ‖q.1 - x‖ ≤ bandwidth C δ (n ^ p) then (1 : ℝ) else 0) 1 zero_le_one
            (hballMeas (fun n => bandwidth C δ (n ^ p)))
            (hballBound (fun n => bandwidth C δ (n ^ p)))
            (fun n x => hballSupp _ _ (hradius n) x)
          have hpopBall := hprofileResponsePopulation (kernel (d := dx) KernelKind.naive)
            (hkernelMeas _) (hkernelIntegrable _) (hkernelSupport _)
            (fun u => abs_le.mpr ⟨by linarith [hkernelNonneg (d := dx) KernelKind.naive u],
              hkernelBound _ u⟩)
            (fun _ => (1 : ℝ)) (integrable_const 1)
          filter_upwards [hsubOriginal, hH2, hH3, hH4, hdata] with ω hωT hω2 hω3 hω4 hωd
          filter_upwards [hωT, hω2, hω3, hω4, hpopulation, hpopBall] with x hxT hx2 hx3 hx4 hxpop hxball
          have hT' : Tendsto (fun n : ℕ => (massScale ((n + 1) ^ p))⁻¹ *
              ∑ i ∈ Finset.range ((n + 1) ^ p),
                ψ ((bandwidth C δ ((n + 1) ^ p))⁻¹ • ((S i ω).1 - x)) * h (S i ω).2) atTop
              (𝓝 ((density x * ∫ u, ψ u) * ∫ y, h y ∂μ.condKernel x)) := by
            have h1 := hxT.add (hxpop.comp hmtend)
            rw [zero_add] at h1
            refine h1.congr (fun n => ?_)
            have hm : (0 : ℝ) < (((n + 1) ^ p : ℕ) : ℝ) := by
              exact_mod_cast pow_pos (Nat.succ_pos n) p
            have hb := pow_pos (hbandwidthPos _ (pow_pos (Nat.succ_pos n) p)) dx
            simp only [Function.comp_apply]
            dsimp only [massScale]
            field_simp
            ring
          have hpopx : Tendsto (fun N : ℕ => (bandwidth C δ N ^ dx)⁻¹ *
              (fun r : ℝ => ∫ q, (if ‖q.1 - x‖ ≤ r then (1 : ℝ) else 0) ∂μ) (bandwidth C δ N))
              atTop (𝓝 ((density x * ∫ u, kernel (d := dx) KernelKind.naive u) *
                ∫ y, (fun _ => (1 : ℝ)) y ∂μ.condKernel x)) := by
            refine hxball.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with N hN
            have hb := hbandwidthPos N hN
            congr 1
            apply integral_congr_ae
            filter_upwards with q
            have hiff : ‖(bandwidth C δ N)⁻¹ • (q.1 - x)‖ ≤ 1 ↔ ‖q.1 - x‖ ≤ bandwidth C δ N := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), ← div_eq_inv_mul,
                div_le_one hb]
            simp only [kernel, mul_one]
            by_cases hq : ‖q.1 - x‖ ≤ bandwidth C δ N
            · rw [if_pos (hiff.mpr hq), if_pos hq]
            · rw [if_neg (fun h' => hq (hiff.mp h')), if_neg hq]
          have hfull := hinterp massScale (fun N => rfl) hδd p hp ψ hψsupp hψbound
            (hprofileScaleControl ψ hψcont) (fun i => (S i ω).1) (fun i => h (S i ω).2) x g
            ((density x * ∫ u, ψ u) * ∫ y, h y ∂μ.condKernel x) _ C'
            (fun r : ℝ => ∫ q, (if ‖q.1 - x‖ ≤ r then (1 : ℝ) else 0) ∂μ) hg
            (fun i => hbounded _ (hωd i).2) hC' hT' hpopx hx2 hx3
            (hx4.comp (tendsto_add_atTop_nat 1))
          have hfin := hfull.sub hxpop
          rw [sub_self] at hfin
          exact hfin
        filter_upwards [hnoise] with ω hω
        filter_upwards [hω, hpopulation] with x hn hp
        have hh := hn.add hp
        simpa only [sub_add_cancel, zero_add] using hh
      have hscalarKernelLaw : ∀ (h : EuclideanSpace ℝ (Fin dy) → ℝ) (g : ℝ),
          (∀ y ∈ Ys, |h y| ≤ g) → Integrable (fun p => h p.2) μ →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => PrescAnalytics.KNN.weightedMean
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
              atTop (𝓝 (∫ y, h y ∂μ.condKernel x)) := by
        intro h g hbounded hint
        have hkb : ∀ u : EuclideanSpace ℝ (Fin dx), |kernel K u| ≤ 1 := by
          intro u
          rw [abs_of_nonneg (hkernelNonneg K u)]
          exact hkernelBound K u
        have hnum := hprofileStrongLaw (kernel K) (hkernelMeas K) (hkernelCont K)
          (hkernelSupport K) hkb h g hbounded hint
        have hden := hprofileStrongLaw (kernel K) (hkernelMeas K) (hkernelCont K)
          (hkernelSupport K) hkb (fun _ => 1) 1 (by intro y hy; norm_num) (integrable_const 1)
        filter_upwards [hnum, hden] with ω hnumω hdenω
        filter_upwards [hnumω, hdenω, hdensityPositive] with x hnumx hdenx hfx
        have hcoef : density x * (∫ u : EuclideanSpace ℝ (Fin dx), kernel K u) ≠ 0 :=
          (mul_pos hfx hkernelIntegralPos).ne'
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hdenx
        have hh := hnumx.div hdenx hcoef
        have hval : (density x * (∫ u : EuclideanSpace ℝ (Fin dx), kernel K u) *
            (∫ y, h y ∂μ.condKernel x)) /
            (density x * (∫ u : EuclideanSpace ℝ (Fin dx), kernel K u)) =
            ∫ y, h y ∂μ.condKernel x := mul_div_cancel_left₀ _ hcoef
        rw [hval] at hh
        apply hh.congr'
        filter_upwards [hmassScalePos] with N hN
        simp only [kernelScore, PrescAnalytics.KNN.weightedMean, kernelWeight, mul_one, Pi.div_apply]
        rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_div_div_cancel_right₀ hN.ne']
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (Finset.mem_range.mp hi)]
        ring
      have hkernelDenominator : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          ∀ᶠ N in atTop, 0 < ∑ i ∈ Finset.range N,
            kernelScore K C δ (fun i => (S i ω).1) x N i := by
        have hh := hscalarKernelLaw (fun _ => 1) 1 (by intro y hy; norm_num) (integrable_const 1)
        filter_upwards [hh] with ω hω
        filter_upwards [hω] with x hx
        have hlim : Tendsto (fun N => PrescAnalytics.KNN.weightedMean
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) (fun _ => 1) N)
            atTop (𝓝 (1 : ℝ)) := by simpa using hx
        filter_upwards [hlim.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
        have hnonneg : 0 ≤ ∑ i ∈ Finset.range N,
            kernelScore K C δ (fun i => (S i ω).1) x N i :=
          Finset.sum_nonneg (fun i hi => hkernelNonneg K _)
        by_contra hn
        have hzero : (∑ i ∈ Finset.range N, kernelScore K C δ (fun i => (S i ω).1) x N i) = 0 :=
          le_antisymm (le_of_not_gt hn) hnonneg
        simp only [PrescAnalytics.KNN.weightedMean, kernelWeight, hzero, div_zero,
          ite_self, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hN
      have hkernelAllCosts : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          ∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
            atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x)) := by
        obtain ⟨D0, hD0count, hD0dense⟩ := TopologicalSpace.exists_countable_dense Z
        let D : Set (EuclideanSpace ℝ (Fin dz)) := Subtype.val '' D0
        have hDcount : D.Countable := hD0count.image _
        have hDZ : D ⊆ Z := by rintro z ⟨d, hd, rfl⟩; exact d.property
        have hZD : Z ⊆ closure D := by
          intro z hz
          apply Metric.mem_closure_iff.mpr
          intro ε hε
          obtain ⟨d, hball, hd⟩ := Metric.dense_iff.mp hD0dense ⟨z, hz⟩ ε hε
          refine ⟨d, ⟨d, hd, rfl⟩, ?_⟩
          simpa only [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hball
        have hfixed : ∀ z ∈ D, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
              atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x)) := by
          intro z hz
          obtain ⟨g, hg⟩ := hcost.1 z (hDZ hz)
          exact hscalarKernelLaw (c z) g hg (h3.1 z (hDZ hz))
        have hdenseAE : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ z ∈ D,
            Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
              atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x)) := by
          filter_upwards [(ae_ball_iff hDcount).mpr hfixed] with ω hω
          exact (ae_ball_iff hDcount).mpr hω
        filter_upwards [hdata, hdenseAE, hkernelDenominator] with ω hω hdense hden
        filter_upwards [hdense, hden, hconditionalContinuous] with x hx hdenx hF
        apply hpointwiseFromDense (kernelWeight K C δ (fun i => (S i ω).1) x)
          (fun i => (S i ω).2) (fun z => PrescAnalytics.KNN.condCost μ c z x)
          D hDZ hZD (fun i => (hω i).2) hF _ hx
        filter_upwards [hdenx] with N hN
        refine ⟨?_, ?_⟩
        · intro i hi
          unfold kernelWeight
          rw [if_pos hi]
          exact div_nonneg (hkernelNonneg K _) hN.le
        · exact hnormalizeSum (kernelScore K C δ (fun i => (S i ω).1) x) N hN.ne'
      have hlevelSets : ∀ n m : ℕ, ∃ E : Set (EuclideanSpace ℝ (Fin dy)), IsClosed E ∧
          ∀ y ∈ Ys, (y ∈ E ↔ ∀ z ∈ Z, (m : ℝ) ≤ ‖z‖ → (n : ℝ) ≤ c z y) := by
        intro n m
        let T : Set Ys := {y | ∀ z ∈ Z, (m : ℝ) ≤ ‖z‖ → (n : ℝ) ≤ c z y}
        have hT : IsClosed T := by
          dsimp [T]
          simp only [Set.ofPred_forall]
          apply isClosed_iInter
          intro z
          apply isClosed_iInter
          intro hz
          apply isClosed_iInter
          intro hr
          apply isClosed_le continuous_const
          apply continuousOn_iff_continuous_domRestrict.mp
          exact hcost.2.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hz, hy⟩)
        obtain ⟨E, hE, hEq⟩ := isClosed_induced_iff.mp hT
        refine ⟨E, hE, ?_⟩
        intro y hy
        exact Set.ext_iff.mp hEq ⟨y, hy⟩
      choose levelSet hlevelClosed hlevelSpec using hlevelSets
      have htailFromLevels : ∀ (w : ℕ → ℕ → ℝ)
          (ys : ℕ → EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)),
          (∀ i, ys i ∈ Ys) → x ∈ Xs →
          (∀ n m : ℕ, Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure w ys N (levelSet n m))
            atTop (𝓝 ((μ.condKernel x) (levelSet n m)).toReal)) →
          Bornology.IsBounded Z ∨ ∃ p > 0, ∀ M : ℝ, ∃ D ⊆ Ys, ∃ R : ℝ,
            (∀ z ∈ Z, R ≤ ‖z‖ → ∀ y ∈ D, M ≤ c z y) ∧
            ∃ q, p ≤ q ∧ Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure w ys N D)
              atTop (𝓝 q) := by
        intro w ys x hys hx hconv
        rcases h5.2.2 with hb | ⟨hbelow, hcoercive⟩
        · exact Or.inl hb
        · right
          obtain ⟨D0, hD0Y, hD0meas, hD0pos, hD0coercive⟩ := hcoercive x hx
          let p : ℝ := ((μ.condKernel x) D0).toReal
          have hp : 0 < p := ENNReal.toReal_pos hD0pos.ne' (measure_ne_top _ _)
          refine ⟨p, hp, ?_⟩
          intro M
          obtain ⟨n, hn⟩ := exists_nat_ge M
          obtain ⟨r, hr⟩ := hD0coercive (n : ℝ)
          obtain ⟨m, hm⟩ := exists_nat_ge r
          let D : Set (EuclideanSpace ℝ (Fin dy)) := Ys ∩ levelSet n m
          have hD0sub : D0 ⊆ levelSet n m := by
            intro y hy
            apply (hlevelSpec n m y (hD0Y hy)).mpr
            intro z hz hnorm
            exact hr z hz (hm.trans hnorm) y hy
          refine ⟨D, Set.inter_subset_left, (m : ℝ), ?_,
            ((μ.condKernel x) (levelSet n m)).toReal, ?_, ?_⟩
          · intro z hz hnorm y hy
            exact hn.trans ((hlevelSpec n m y hy.1).mp hy.2 z hz hnorm)
          · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hD0sub)
          · have heq : ∀ N, PrescAnalytics.KNN.weightedMeasure w ys N D =
                PrescAnalytics.KNN.weightedMeasure w ys N (levelSet n m) := by
              intro N
              unfold PrescAnalytics.KNN.weightedMeasure PrescAnalytics.KNN.weightedMean
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [D]
              by_cases hmem : ys i ∈ levelSet n m <;> simp [hmem, hys i]
            simpa only [heq] using hconv n m
      have hlevelLaw : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ n m : ℕ,
          Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N (levelSet n m))
            atTop (𝓝 ((μ.condKernel x) (levelSet n m)).toReal) := by
        have heach : ∀ n m : ℕ, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N (levelSet n m))
              atTop (𝓝 ((μ.condKernel x) (levelSet n m)).toReal) := by
          intro n m
          have hb : ∀ y ∈ Ys, |(levelSet n m).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y| ≤ 1 := by
            intro y hy
            by_cases hm : y ∈ levelSet n m <;> simp [hm]
          have hint : Integrable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
              (levelSet n m).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) p.2) μ := by
            apply Integrable.mono' (integrable_const 1)
            · exact ((measurable_const.indicator (hlevelClosed n m).measurableSet).comp
                measurable_snd).aestronglyMeasurable
            · filter_upwards [hYs] with p hp
              simpa only [Real.norm_eq_abs] using hb p.2 hp
          have hh := hscalarKernelLaw ((levelSet n m).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ)) 1 hb hint
          filter_upwards [hh] with ω hω
          filter_upwards [hω] with x hx
          have heq : (∫ y, (levelSet n m).indicator (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂μ.condKernel x) =
              ((μ.condKernel x) (levelSet n m)).toReal := integral_indicator_one
                (hlevelClosed n m).measurableSet
          simpa only [heq, PrescAnalytics.KNN.weightedMeasure] using hx
        have hall : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N (levelSet n m))
              atTop (𝓝 ((μ.condKernel x) (levelSet n m)).toReal) :=
          ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun m => heach n m))
        filter_upwards [hall] with ω hω
        exact ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun m => hω n m))
      have hqueryXs : ∀ᵐ x ∂(μ.map Prod.fst), x ∈ Xs := by
        have hh : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.1 ∈ Xs := by
          rw [μ.disintegrate μ.condKernel]
          exact hXs
        filter_upwards [Measure.ae_ae_of_ae_compProd hh] with x hx
        obtain ⟨y, hy⟩ := hx.exists
        exact hy
      have hkernelStatistics : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (∀ᶠ N in atTop, 0 < ∑ i ∈ Finset.range N,
            kernelScore K C δ (fun i => (S i ω).1) x N i) ∧
          (∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
            atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x))) ∧
          (Bornology.IsBounded Z ∨ ∃ p > 0, ∀ M : ℝ, ∃ D ⊆ Ys, ∃ R : ℝ,
            (∀ z ∈ Z, R ≤ ‖z‖ → ∀ y ∈ D, M ≤ c z y) ∧
            ∃ q, p ≤ q ∧ Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N D)
              atTop (𝓝 q)) := by
        filter_upwards [hdata, hkernelDenominator, hkernelAllCosts, hlevelLaw] with ω hω hd hc hl
        filter_upwards [hd, hc, hl, hqueryXs] with x hdx hcx hlx hx
        exact ⟨hdx, hcx, htailFromLevels
          (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) x
          (fun i => (hω i).2) hx hlx⟩
      have hmomentStatistics : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (∀ a : Fin dx, Tendsto (fun N =>
            (∑ j ∈ Finset.range N, kernelScore K C δ (fun i => (S i ω).1) x N j *
              ((S j ω).1 - x) a) / (massScale N * bandwidth C δ N)) atTop (𝓝 0)) ∧
          ∃ Q : Matrix (Fin dx) (Fin dx) ℝ, Q.det ≠ 0 ∧
            Tendsto (fun N => (massScale N * bandwidth C δ N ^ 2)⁻¹ •
              localMatrix K C δ (fun i => (S i ω).1) x N) atTop (𝓝 Q) := by
        have hfirstBound : ∀ a : Fin dx, ∀ u : EuclideanSpace ℝ (Fin dx), |kernel K u * u a| ≤ 1 := by
          intro a u
          by_cases hu : ‖u‖ ≤ 1
          · rw [abs_mul, abs_of_nonneg (hkernelNonneg K u)]
            have ha₀ : |u a| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u a
            have ha : |u a| ≤ 1 := ha₀.trans hu
            exact (mul_le_mul (hkernelBound K u) ha (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          · simp only [kernel, if_neg hu, zero_mul, abs_zero, zero_le_one]
        have hsecondBound : ∀ a b : Fin dx, ∀ u : EuclideanSpace ℝ (Fin dx),
            |kernel K u * u a * u b| ≤ 1 := by
          intro a b u
          by_cases hu : ‖u‖ ≤ 1
          · rw [abs_mul]
            have hb₀ : |u b| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u b
            have hb : |u b| ≤ 1 := hb₀.trans hu
            exact (mul_le_mul (hfirstBound a u) hb (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          · simp only [kernel, if_neg hu, zero_mul, abs_zero, zero_le_one]
        have hfirstLaw : ∀ a : Fin dx, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => (massScale N)⁻¹ * ∑ i ∈ Finset.range N,
              kernel K ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) a)) atTop (𝓝 0) := by
          intro a
          have hh := hprofileStrongLaw (fun u => kernel K u * u a)
            ((hkernelMeas K).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).measurable)
            ((hkernelCont K).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).continuousOn)
            ((Function.support_mul_subset_left _ _).trans (hkernelSupport K))
            (hfirstBound a) (fun _ => 1) 1 (by intro y hy; norm_num) (integrable_const 1)
          simpa only [hfirstIntegralZero, mul_zero, zero_mul, mul_one] using hh
        have hsecondLaw : ∀ a b : Fin dx, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            Tendsto (fun N => (massScale N)⁻¹ * ∑ i ∈ Finset.range N,
              kernel K ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) a) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) b)) atTop
              (𝓝 (density x * momentMatrix a b)) := by
          intro a b
          have hh := hprofileStrongLaw (fun u => kernel K u * u a * u b)
            (((hkernelMeas K).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).measurable).mul
              (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) b).measurable)
            (((hkernelCont K).mul (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) a).continuousOn).mul
              (PiLp.continuous_apply 2 (fun _ : Fin dx => ℝ) b).continuousOn)
            ((Function.support_mul_subset_left _ _).trans
              ((Function.support_mul_subset_left _ _).trans (hkernelSupport K)))
            (hsecondBound a b) (fun _ => 1) 1 (by intro y hy; norm_num) (integrable_const 1)
          simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one, momentMatrix] using hh
        have hfirstAll : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ a : Fin dx,
            Tendsto (fun N => (massScale N)⁻¹ * ∑ i ∈ Finset.range N,
              kernel K ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) a)) atTop (𝓝 0) := by
          filter_upwards [ae_all_iff.mpr hfirstLaw] with ω hω
          exact ae_all_iff.mpr hω
        have hsecondAll : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ a b : Fin dx,
            Tendsto (fun N => (massScale N)⁻¹ * ∑ i ∈ Finset.range N,
              kernel K ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) a) *
                (((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) b)) atTop
              (𝓝 (density x * momentMatrix a b)) := by
          filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hsecondLaw a))] with ω hω
          exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (hω a))
        filter_upwards [hfirstAll, hsecondAll] with ω hf hs
        filter_upwards [hf, hs, hdensityPositive] with x hfx hsx hdens
        constructor
        · intro a
          apply (hfx a).congr'
          filter_upwards [eventually_gt_atTop 0] with N hN
          have hb := hbandwidthPos N hN
          have hm : 0 < massScale N := mul_pos (by exact_mod_cast hN) (pow_pos hb _)
          simp only [PiLp.smul_apply, smul_eq_mul, kernelScore]
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          field_simp
          <;> ring
        · refine ⟨density x • momentMatrix, ?_, ?_⟩
          · rw [Matrix.det_smul]
            exact mul_ne_zero (pow_ne_zero _ hdens.ne') hmomentMatrixDet
          · apply tendsto_pi_nhds.mpr
            intro a
            apply tendsto_pi_nhds.mpr
            intro b
            apply (hsx a b).congr'
            filter_upwards [eventually_gt_atTop 0] with N hN
            have hb := hbandwidthPos N hN
            have hm : 0 < massScale N := mul_pos (by exact_mod_cast hN) (pow_pos hb _)
            simp only [Matrix.smul_apply, smul_eq_mul, localMatrix, PiLp.smul_apply,
              kernelScore, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            field_simp
            <;> ring
      have hrawStatistics : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (∀ᶠ N in atTop, 0 < ∑ i ∈ Finset.range N,
            kernelScore K C δ (fun i => (S i ω).1) x N i) ∧
          (∀ ε > 0, ∀ᶠ N in atTop, ∀ i < N,
            kernelScore K C δ (fun i => (S i ω).1) x N i ≠ 0 →
            |localCorrection K C δ (fun i => (S i ω).1) x N i - 1| ≤ ε) ∧
          (∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
            (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
            atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x))) ∧
          (Bornology.IsBounded Z ∨ ∃ p > 0, ∀ M : ℝ, ∃ D ⊆ Ys, ∃ R : ℝ,
            (∀ z ∈ Z, R ≤ ‖z‖ → ∀ y ∈ D, M ≤ c z y) ∧
            ∃ q, p ≤ q ∧ Tendsto (fun N => PrescAnalytics.KNN.weightedMeasure
              (kernelWeight K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N D)
              atTop (𝓝 q)) := by
        filter_upwards [hkernelStatistics, hmomentStatistics] with ω hk hm
        filter_upwards [hk, hm] with x hkx hmx
        obtain ⟨hm1, Q, hQ, hm2⟩ := hmx
        have hscale : ∀ᶠ N in atTop, 0 < massScale N * bandwidth C δ N ^ 2 := by
          filter_upwards [hmassScalePos, eventually_gt_atTop 0] with N hmassN hN
          exact mul_pos hmassN (sq_pos_of_pos (hbandwidthPos N hN))
        have hInvBound := hscaledInverseBound
          (localMatrix K C δ (fun i => (S i ω).1) x)
          (fun N => massScale N * bandwidth C δ N ^ 2) Q hscale hm2 hQ
        have hcorr := hcorrectionFromMoments (fun i => (S i ω).1) x massScale
          hmassScalePos hm1 hInvBound
        exact ⟨hkx.1, hcorr, hkx.2⟩
      have hstatistics : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (∀ᶠ N in atTop,
            (∀ i < N, 0 ≤ localWeight false K C δ (fun i => (S i ω).1) x N i) ∧
            (∑ i ∈ Finset.range N, localWeight false K C δ (fun i => (S i ω).1) x N i) = 1) ∧
          (∀ z ∈ Z, Tendsto (fun N => PrescAnalytics.KNN.weightedCost c
            (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z)
            atTop (𝓝 (PrescAnalytics.KNN.condCost μ c z x))) ∧
          (Bornology.IsBounded Z ∨ ∃ p > 0, ∀ M : ℝ, ∃ D ⊆ Ys, ∃ R : ℝ,
            (∀ z ∈ Z, R ≤ ‖z‖ → ∀ y ∈ D, M ≤ c z y) ∧
            ∀ᶠ N in atTop, p ≤ PrescAnalytics.KNN.weightedMeasure
              (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N D) := by
        filter_upwards [hdata, hrawStatistics] with ω hω hraw
        filter_upwards [hraw] with x hx
        obtain ⟨hpos, hsmall, hpoint, htail⟩ := hx
        have ht := hnormalizeTransfer (kernelScore K C δ (fun i => (S i ω).1) x)
          (localCorrection K C δ (fun i => (S i ω).1) x)
          (fun N i => hkernelNonneg K _) hpos hsmall
        have hnormKernel : normalize (kernelScore K C δ (fun i => (S i ω).1) x) =
            kernelWeight K C δ (fun i => (S i ω).1) x := rfl
        have hnormLocal : normalize (fun N i => kernelScore K C δ (fun i => (S i ω).1) x N i *
            localCorrection K C δ (fun i => (S i ω).1) x N i) =
            localWeight false K C δ (fun i => (S i ω).1) x := by
          funext N i
          simp only [normalize, localWeight, localScore, Bool.false_eq_true, ↓reduceIte]
        rw [hnormKernel, hnormLocal] at ht
        refine ⟨ht.1, ?_, ?_⟩
        · intro z hz
          obtain ⟨g, hg⟩ := hcost.1 z hz
          exact ht.2 (fun i => c z (S i ω).2) g (PrescAnalytics.KNN.condCost μ c z x)
            (fun i => hg _ (hω i).2) (hpoint z hz)
        · rcases htail with hbounded | ⟨p, hp, hfamily⟩
          · exact Or.inl hbounded
          · right
            refine ⟨p / 2, half_pos hp, ?_⟩
            intro M
            obtain ⟨D, hDY, R, hR, q, hpq, hDlim⟩ := hfamily M
            have hDlim' := ht.2 (fun i => D.indicator 1 (S i ω).2) 1 q (by
              intro i
              by_cases hi : (S i ω).2 ∈ D <;> simp [hi]) hDlim
            refine ⟨D, hDY, R, hR, ?_⟩
            exact hDlim'.eventually (eventually_ge_nhds (by linarith : p / 2 < q))
      have hconclusion : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (PrescAnalytics.KNN.optSet μ c Z x).Nonempty ∧
          (∀ᶠ N in atTop, (prescription (.local K) C δ c Z S N ω x).Nonempty) ∧
          ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
            (∀ᶠ N in atTop, zN N ∈ prescription (.local K) C δ c Z S N ω x) →
            (∀ zstar ∈ PrescAnalytics.KNN.optSet μ c Z x,
              Tendsto (fun N => PrescAnalytics.KNN.condCost μ c (zN N) x) atTop
                (𝓝 (PrescAnalytics.KNN.condCost μ c zstar x))) ∧
            Tendsto (fun N => Metric.infDist (zN N) (PrescAnalytics.KNN.optSet μ c Z x))
              atTop (𝓝 0) := by
        filter_upwards [hdata, hsampleContinuous, hstatistics] with ω hω hc hstat
        filter_upwards [hopt, hconditionalContinuous, hstat] with x hx hF hxstat
        obtain ⟨hw, hpoint, htail⟩ := hxstat
        obtain ⟨zs, hzs⟩ := hx
        obtain ⟨B, hB, hzsB, hBZ, htrap⟩ := htrapping
          (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2)
          (fun z => PrescAnalytics.KNN.condCost μ c z x)
          (fun i => (hω i).2) hw hpoint htail zs hzs.1
        have hU := hweightedUniform (localWeight false K C δ (fun i => (S i ω).1) x)
          (fun i => (S i ω).2) (fun z => PrescAnalytics.KNN.condCost μ c z x)
          (fun i => (hω i).2) hw hF hpoint B hBZ hB
        have hM := hminimizers (fun z => PrescAnalytics.KNN.condCost μ c z x)
          (fun N => PrescAnalytics.KNN.weightedCost c
            (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N)
          B hB ⟨zs, hzsB⟩ hBZ hF (hc x) ⟨zs, hzsB, htrap⟩ hU ⟨zs, hzsB, hzs⟩
        refine ⟨⟨zs, hzs⟩, ?_⟩
        simpa only [prescription, methodWeight, PrescAnalytics.KNN.weightedArgmin,
          PrescAnalytics.KNN.optSet] using hM
      have hsame : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ᶠ N in atTop,
          prescription (.nonnegative K) C δ c Z S N ω x = prescription (.local K) C δ c Z S N ω x := by
        filter_upwards [hrawStatistics] with ω hraw
        filter_upwards [hraw] with x hx
        filter_upwards [hx.2.1 (1 / 2) (by norm_num)] with N hN
        have hscore : ∀ i ∈ Finset.range N, localScore true K C δ (fun i => (S i ω).1) x N i =
            localScore false K C δ (fun i => (S i ω).1) x N i := by
          intro i hi
          simp only [localScore, ↓reduceIte, Bool.false_eq_true]
          by_cases hk : kernelScore K C δ (fun i => (S i ω).1) x N i = 0
          · simp [hk]
          · have h := hN i (Finset.mem_range.mp hi) hk
            rw [max_eq_left (by linarith [(abs_le.mp h).1])]
        have hw : ∀ i, methodWeight (.nonnegative K) C δ (fun i => (S i ω).1) x N i =
            methodWeight (.local K) C δ (fun i => (S i ω).1) x N i := by
          intro i
          simp only [methodWeight, localWeight]
          split_ifs with hi
          · rw [hscore i (Finset.mem_range.mpr hi), Finset.sum_congr rfl hscore]
          · rfl
        ext z
        simp only [prescription, PrescAnalytics.KNN.weightedArgmin, PrescAnalytics.KNN.weightedCost,
          PrescAnalytics.KNN.weightedMean, Set.mem_setOf_eq, hw]
      constructor
      · filter_upwards [hconclusion, hsame] with ω hω hs
        filter_upwards [hω, hs] with x hx hsx
        refine ⟨hx.1, ?_, fun zN hzN => (hx.2.2 zN ?_).1⟩
        · filter_upwards [hx.2.1, hsx] with N h1 h2
          rwa [h2]
        · filter_upwards [hzN, hsx] with N h1 h2
          rwa [← h2]
      · filter_upwards [hconclusion, hsame] with ω hω hs
        filter_upwards [hω, hs] with x hx hsx
        refine ⟨hx.1, ?_, fun zN hzN => (hx.2.2 zN ?_).2⟩
        · filter_upwards [hx.2.1, hsx] with N h1 h2
          rwa [h2]
        · filter_upwards [hzN, hsx] with N h1 h2
          rwa [← h2])
