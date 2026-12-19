-- Prove2me | solution 1 for UniformKIV.linear_gaussian_coupling_asymptotic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:43:11.675072+00:00
-- url     : https://prove2.me/submissions/92567bbc-bc9b-47dd-9856-8b8065e2300a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Theorems.hex_9e.hex_aa.Thm_UniformKIV_bounded_hilbert_coupling
import Theorems.hex_4b.hex_07.Thm_UniformKIV_localWidth_Sigma_asymptotic
import Theorems.hex_e9.hex_5e.Thm_UniformKIV_U_norm_asymptotic
import Theorems.hex_f1.hex_8f.Thm_UniformKIV_localWidth_polyDecay

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV


namespace UniformKIV.LGC

theorem glue {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X) (hf : Measurable f)
    (π0 : Measure (X × Y)) [IsProbabilityMeasure π0] (h1 : π0.map Prod.fst = P.map f) :
    ∃ π : Measure (Ω × Y), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧
      π.map Prod.snd = π0.map Prod.snd ∧
      ∀ B : Set (X × Y), MeasurableSet B → π {p | (f p.1, p.2) ∈ B} = π0 B := by
  set κ := π0.condKernel
  refine ⟨P ⊗ₘ (κ.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · have hB : ∀ B : Set (X × Y), MeasurableSet B →
        (P ⊗ₘ (κ.comap f hf)) {p | (f p.1, p.2) ∈ B} = π0 B := by
      intro B hB
      have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
        (hf.comp measurable_fst).prodMk measurable_snd hB
      rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
      simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
      rw [Measure.fst, h1]
      exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
        (Kernel.measurable_kernel_prodMk_left hB) hf).symm
    ext t ht
    rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
    have := hB (Set.univ ×ˢ t) (MeasurableSet.univ.prod ht)
    simp only [Set.mem_prod, Set.mem_univ, true_and] at this
    rw [show Prod.snd ⁻¹' t = {p : Ω × Y | p.2 ∈ t} from rfl, this, Set.univ_prod]
  · intro B hB
    have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
      (hf.comp measurable_fst).prodMk measurable_snd hB
    rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
    simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    rw [Measure.fst, h1]
    exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
      (Kernel.measurable_kernel_prodMk_left hB) hf).symm


theorem log_le_rpow_ev (c k δ : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (c * (n : ℝ) ^ k) ≤ (n : ℝ) ^ δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (|Real.log c| + 2 * k / δ + 1), eventually_ge_atTop 1]
    with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set t := (n : ℝ) ^ (δ / 2) with ht_def
  have hlog : Real.log (c * (n : ℝ) ^ k) = Real.log c + k * Real.log n := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn0 k).ne', Real.log_rpow hn0]
  have hl : Real.log n ≤ t / (δ / 2) := Real.log_le_rpow_div hn0.le (by positivity)
  have htt : (n : ℝ) ^ δ = t * t := by
    rw [ht_def, ← Real.rpow_add hn0]; ring_nf
  have hA : 0 ≤ 2 * k / δ := by positivity
  have hkl : k * Real.log n ≤ 2 * k / δ * t := by
    have := mul_le_mul_of_nonneg_left hl hk
    calc k * Real.log n ≤ k * (t / (δ / 2)) := this
      _ = 2 * k / δ * t := by field_simp
  rw [hlog, htt]
  have hlc := le_abs_self (Real.log c)
  have ht1 : 1 ≤ t := by linarith [abs_nonneg (Real.log c)]
  nlinarith [abs_nonneg (Real.log c)]


theorem termA (C2 B0 ρx γ lam n m sS sX b : ℝ) (hlam0 : 0 < lam) (hρ1 : 1 < ρx)
    (hγ : γ = 1 / (2 * ρx - 2) - 1 / 2) (hγ0 : 0 < γ) (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hm1 : lam ^ (-(ρx - 1)) * n ^ b ≤ m) (hsX : sX ≤ B0 * m ^ (-γ))
    (hsS : sS ≤ C2 / lam * sX) (hC2 : 0 ≤ C2) (hB0 : 0 ≤ B0) :
    sS ≤ C2 * B0 * lam ^ (-ρx / 2) * n ^ (-(b * γ)) := by
  have hn0 : 0 < n := by linarith
  have hx0 : 0 < lam ^ (-(ρx - 1)) * n ^ b :=
    mul_pos (Real.rpow_pos_of_pos hlam0 _) (Real.rpow_pos_of_pos hn0 _)
  have h1 : m ^ (-γ) ≤ (lam ^ (-(ρx - 1)) * n ^ b) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hm1 (by linarith)
  have h2 : (lam ^ (-(ρx - 1)) * n ^ b) ^ (-γ) = lam ^ (1 - ρx / 2) * n ^ (-(b * γ)) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam0 _).le (Real.rpow_pos_of_pos hn0 _).le,
      ← Real.rpow_mul hlam0.le, ← Real.rpow_mul hn0.le]
    have hne : ρx - 1 ≠ 0 := by linarith
    congr 2
    · rw [hγ, show 2 * ρx - 2 = 2 * (ρx - 1) by ring]; field_simp; ring
    · ring
  have h3 : C2 / lam * lam ^ (1 - ρx / 2) = C2 * lam ^ (-ρx / 2) := by
    rw [show (1 - ρx / 2) = 1 + (-ρx / 2) by ring, Real.rpow_add hlam0, Real.rpow_one]
    field_simp
  calc sS ≤ C2 / lam * sX := hsS
    _ ≤ C2 / lam * (B0 * m ^ (-γ)) := mul_le_mul_of_nonneg_left hsX (div_nonneg hC2 hlam0.le)
    _ ≤ C2 / lam * (B0 * (lam ^ (1 - ρx / 2) * n ^ (-(b * γ)))) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hB0)
          (div_nonneg hC2 hlam0.le)
    _ = C2 * B0 * lam ^ (-ρx / 2) * n ^ (-(b * γ)) := by
        rw [show C2 / lam * (B0 * (lam ^ (1 - ρx / 2) * n ^ (-(b * γ)))) =
          (C2 / lam * lam ^ (1 - ρx / 2)) * B0 * n ^ (-(b * γ)) by ring, h3]; ring

theorem termB (Mt K ε ρx lam mu n m b : ℝ) (hMt : 0 ≤ Mt) (hK : 0 < K) (hε : 0 < ε)
    (hρ1 : 1 < ρx) (hρ2 : ρx ≤ 2) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu)
    (hmulam : mu ≤ lam) (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hm1 : lam ^ (-(ρx - 1)) * n ^ b ≤ m) (hm2 : m ≤ 2 * (lam ^ (-(ρx - 1)) * n ^ b))
    (hlog2 : Real.log (8 * K ^ 2 * n ^ (3 + 2 * b)) ≤ n ^ b)
    (ht2 : mu ^ (-1 : ℝ) * lam ^ (-(3 * ρx - 3)) ≤ K * n ^ (1 - ε))
    (ht3 : mu ^ (-1 : ℝ) ≤ K * n ^ (1 - ε)) :
    Mt / Real.sqrt (lam * mu) * m ^ 2 * Real.log (m ^ 2 / (1 / (2 * n))) / Real.sqrt n ≤
      4 * Mt * Real.sqrt K * lam ^ (-ρx / 2) * n ^ (3 * b - ε / 2) := by
  have hn0 : 0 < n := by linarith
  set L := lam ^ (-(ρx - 1)) with hL
  set N := n ^ b with hN
  have hL0 : 0 < L := Real.rpow_pos_of_pos hlam0 _
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hN1 : 1 ≤ N := Real.one_le_rpow hn hb
  have hL1 : 1 ≤ L := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam0 hlam1.le (by linarith)
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hL0 hN0) hm1
  -- L ≤ K n
  have hLK : L ≤ K * n := by
    have a1 : L ≤ lam ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le (by linarith)
    have a2 : lam ^ (-1 : ℝ) ≤ mu ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hmu0 hmulam (by norm_num)
    have a3 : n ^ (1 - ε) ≤ n := by
      calc n ^ (1 - ε) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
        _ = n := Real.rpow_one n
    nlinarith
  have hm2' : m ^ 2 ≤ 4 * L ^ 2 * N ^ 2 := by nlinarith
  have hpow : n ^ (3 + 2 * b) = n ^ 3 * N ^ 2 := by
    rw [Real.rpow_add hn0, hN, show (2 * b) = b * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hn0.le, Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hprod : m ^ 2 / (1 / (2 * n)) ≤ 8 * K ^ 2 * n ^ (3 + 2 * b) := by
    rw [hpow, div_div_eq_mul_div, div_one]
    have h4 : L ^ 2 ≤ (K * n) ^ 2 := pow_le_pow_left₀ hL0.le hLK 2
    calc m ^ 2 * (2 * n) ≤ (4 * L ^ 2 * N ^ 2) * (2 * n) :=
          mul_le_mul_of_nonneg_right hm2' (by positivity)
      _ ≤ (4 * (K * n) ^ 2 * N ^ 2) * (2 * n) := by gcongr
      _ = 8 * K ^ 2 * (n ^ 3 * N ^ 2) := by ring
  have hlog : Real.log (m ^ 2 / (1 / (2 * n))) ≤ N := by
    have hpos : 0 < m ^ 2 / (1 / (2 * n)) := by positivity
    exact (Real.log_le_log hpos hprod).trans hlog2
  -- key: L^2 / sqrt(lam*mu) ≤ lam^(-ρx/2) * sqrt K * n^((1-ε)/2)
  have hkey : L ^ 2 / Real.sqrt (lam * mu) ≤ lam ^ (-ρx / 2) * Real.sqrt K * n ^ ((1 - ε) / 2) := by
    have hl : 0 ≤ L ^ 2 / Real.sqrt (lam * mu) := by positivity
    have hr : 0 ≤ lam ^ (-ρx / 2) * Real.sqrt K * n ^ ((1 - ε) / 2) := by positivity
    rw [← pow_le_pow_iff_left₀ hl hr two_ne_zero]
    have e1 : (L ^ 2 / Real.sqrt (lam * mu)) ^ 2 = lam ^ (-ρx) * (mu ^ (-1 : ℝ) * lam ^ (-(3 * ρx - 3))) := by
      have a : (L ^ 2) ^ 2 = lam ^ (-(4 * ρx - 4)) := by
        rw [hL, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; norm_num; ring_nf
      have b' : lam ^ (-(4 * ρx - 4)) / (lam * mu) = lam ^ (-(4 * ρx - 4) - 1) * mu ^ (-1 : ℝ) := by
        rw [Real.rpow_sub hlam0, Real.rpow_one, Real.rpow_neg_one]; field_simp
      have c : lam ^ (-ρx) * (mu ^ (-1 : ℝ) * lam ^ (-(3 * ρx - 3))) =
          lam ^ (-ρx + -(3 * ρx - 3)) * mu ^ (-1 : ℝ) := by rw [Real.rpow_add hlam0]; ring
      rw [div_pow, Real.sq_sqrt (by positivity), a, b', c]
      congr 2; ring
    have e2 : (lam ^ (-ρx / 2) * Real.sqrt K * n ^ ((1 - ε) / 2)) ^ 2 =
        lam ^ (-ρx) * (K * n ^ (1 - ε)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le,
        ← Real.rpow_natCast (n ^ ((1 - ε) / 2)), ← Real.rpow_mul hn0.le]
      norm_num; ring_nf
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left ht2 (Real.rpow_pos_of_pos hlam0 _).le
  have hsq : Real.sqrt n = n ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow n
  have hfin : N ^ 3 * n ^ ((1 - ε) / 2) / Real.sqrt n = n ^ (3 * b - ε / 2) := by
    rw [hsq, hN, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_sub hn0]
    norm_num; ring_nf
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsl : 0 < Real.sqrt (lam * mu) := Real.sqrt_pos.2 (mul_pos hlam0 hmu0)
  calc Mt / Real.sqrt (lam * mu) * m ^ 2 * Real.log (m ^ 2 / (1 / (2 * n))) / Real.sqrt n
      ≤ Mt / Real.sqrt (lam * mu) * (4 * L ^ 2 * N ^ 2) * N / Real.sqrt n := by
        apply div_le_div_of_nonneg_right _ hsn.le
        have hlog0 : 0 ≤ Real.log (m ^ 2 / (1 / (2 * n))) ∨ Real.log (m ^ 2 / (1 / (2 * n))) < 0 :=
          le_or_gt 0 _
        rcases hlog0 with h | h
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hm2' (by positivity)) hlog h (by positivity)
        · have : Mt / Real.sqrt (lam * mu) * m ^ 2 * Real.log (m ^ 2 / (1 / (2 * n))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
          exact this.trans (by positivity)
    _ = 4 * Mt * (L ^ 2 / Real.sqrt (lam * mu)) * (N ^ 3 / Real.sqrt n) := by ring
    _ ≤ 4 * Mt * (lam ^ (-ρx / 2) * Real.sqrt K * n ^ ((1 - ε) / 2)) * (N ^ 3 / Real.sqrt n) := by
        gcongr
    _ = 4 * Mt * Real.sqrt K * lam ^ (-ρx / 2) * (N ^ 3 * n ^ ((1 - ε) / 2) / Real.sqrt n) := by ring
    _ = 4 * Mt * Real.sqrt K * lam ^ (-ρx / 2) * n ^ (3 * b - ε / 2) := by rw [hfin]

end UniformKIV.LGC

open UniformKIV.LGC in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (ν : Measure Hx) (π : Measure ((Fin n → 𝒵 × 𝒳 × ℝ) × Hx)),
        IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) ∧ IsProbabilityMeasure π ∧
        π.map Prod.fst = sampleLaw M n ∧ π.map Prod.snd = ν ∧
        (π {p | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖(Real.sqrt n)⁻¹ • ∑ i, U M (μ n) (lam n) (p.1 i) - p.2‖}).toReal
          ≤ 1 / (2 * (n : ℝ)) := by
  haveI := hM.1
  obtain ⟨C1, hC1, hcoup⟩ := UniformKIV.bounded_hilbert_coupling
  obtain ⟨C2, hC2, hlw⟩ := UniformKIV.localWidth_Sigma_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias
    hTable2 hTable3
  obtain ⟨Mt, hMt, hU⟩ := UniformKIV.U_norm_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias
    hTable2 hTable3
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD1'⟩ := hD1
  obtain ⟨ε, hε, K, hK, hT2⟩ := hTable2
  have hcm0 : 0 < cm := (hcm 0).1
  have hρ1 : 1 < ρx := hGx.1
  have hωx : 0 < ωx := hGx.2.2.1
  have hcux : 0 < cux := lt_of_lt_of_le hGx.2.2.2.1 hGx.2.2.2.2.1
  have hα1 : α ≤ 1 := hA1.2.1
  have hρ2 : ρx < 2 := by
    have h := hTable3.1
    have : 1 ≤ 1 / ι := by rw [le_div_iff₀ hι0]; linarith
    linarith
  set γ := 1 / (2 * ρx - 2) - 1 / 2 with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    have h2 : 0 < 2 * ρx - 2 := by linarith
    have : 1 / 2 < 1 / (2 * ρx - 2) := by
      rw [div_lt_div_iff₀ (by norm_num) h2]; linarith
    linarith
  set b := ε / 8 with hb
  have hb0 : 0 < b := by positivity
  set a0 := min (b * γ / 2) (ε / 16) with ha0
  have ha00 : 0 < a0 := lt_min (by positivity) (by positivity)
  set B0 := Real.sqrt (cux * ωx * ((ρx - 1) / (2 - ρx))) with hB0
  set K0 := C1 * (C2 * B0 + 4 * Mt * Real.sqrt K + 1) / Real.sqrt cm with hK0
  have hK00 : 0 < K0 := by
    have : 0 < C2 * B0 + 4 * Mt * Real.sqrt K + 1 := by positivity
    exact div_pos (mul_pos hC1 this) (Real.sqrt_pos.2 hcm0)
  refine ⟨a0, K0, ha00, hK00, ?_⟩
  filter_upwards [hlw, hU, eventually_ge_atTop 1,
    log_le_rpow_ev 12 1 (b * γ) (by norm_num) (by norm_num) (by positivity),
    log_le_rpow_ev (8 * K ^ 2) (3 + 2 * b) b (by positivity) (by positivity) hb0]
    with n hlwn hUn hn hlog1 hlog2
  obtain ⟨hUmeas, hU0, hUbd⟩ := hUn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hμ0, hμ1, hl0, hl1, -⟩ := hD1' n
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hι1
    rwa [Real.rpow_one] at this
  obtain ⟨-, ht2, ht3, -⟩ := hT2 n hn
  have hmt := (hcm n).2
  -- choice of m
  set x := lam n ^ (-(ρx - 1)) * (n : ℝ) ^ b with hx
  have hx1 : 1 ≤ x := by
    have e1 : 1 ≤ lam n ^ (-(ρx - 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl0 hl1.le (by linarith)
    have e2 : 1 ≤ (n : ℝ) ^ b := Real.one_le_rpow hn' hb0.le
    nlinarith
  set m := ⌈x⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (by linarith)
  have hmx : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmx2 : (m : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x); linarith
  -- the law of U
  set U' := U M (μ n) (lam n) with hU'
  set ρ := M.P.map U' with hρ
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hUmeas.aemeasurable
  set a := Mt / Real.sqrt (lam n * μ n) with ha
  have hbd : ∀ᵐ y ∂ρ, ‖y‖ ≤ a :=
    (ae_map_iff hUmeas.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 hUbd
  have hmean : ∫ y, y ∂ρ = 0 := by
    rw [hρ, integral_map (f := fun y : Hx => y) hUmeas.aemeasurable aestronglyMeasurable_id]
    exact hU0
  have hη0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hη1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨π0, hπ0, hπ0f, hπ0g, hπ0b⟩ := hcoup ρ a hbd hmean n m hn hm1 _ hη0 hη1
  have hcov : ∫ y, outer y y ∂ρ = SigmaU M (μ n) (lam n) := by
    have hc : Continuous (fun y : Hx => outer y y) := by unfold outer; fun_prop
    rw [hρ, integral_map hUmeas.aemeasurable hc.aestronglyMeasurable]; rfl
  rw [hcov] at hπ0g hπ0b
  -- gluing
  set f : (Fin n → 𝒵 × 𝒳 × ℝ) → (Fin n → Hx) := fun D i => U' (D i) with hf
  have hfm : Measurable f := measurable_pi_lambda _ (fun i => hUmeas.comp (measurable_pi_apply i))
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have h1 : π0.map Prod.fst = (sampleLaw M n).map f := by
    rw [hπ0f]; unfold sampleLaw
    rw [Measure.pi_map_pi (fun i => hUmeas.aemeasurable)]
  obtain ⟨π, hπp, hπf, hπs, hπB⟩ := glue (sampleLaw M n) f hfm π0 h1
  refine ⟨π0.map Prod.snd, π, hπ0g, hπp, hπf, hπs, ?_⟩
  -- the numerical threshold
  set thr := C1 * (Real.sqrt (Real.log (6 / (1 / (2 * (n : ℝ))))) *
      localWidth (SigmaU M (μ n) (lam n)) m +
      a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / (1 / (2 * (n : ℝ)))) / Real.sqrt n) with hthr
  have hsS0 : 0 ≤ localWidth (SigmaU M (μ n) (lam n)) m := Real.sqrt_nonneg _
  have hsx : localWidth (Sx M) m ≤ B0 * (m : ℝ) ^ (-γ) := by
    have := (UniformKIV.localWidth_polyDecay (Sx M) ρx ωx clx cux hGx hρ2 m hm1).2
    rw [hγ]; convert this using 3; ring
  have hA := termA C2 B0 ρx γ (lam n) n m _ _ b hl0 hρ1 hγ hγ0 hn' hb0.le hmx hsx (hlwn m hm1)
    hC2.le (Real.sqrt_nonneg _)
  have hB := termB Mt K ε ρx (lam n) (μ n) n m b hMt.le hK hε hρ1 hρ2.le hl0 hl1 hμ0 hμl hn'
    hb0.le hmx hmx2 hlog2 ht2 ht3
  have h12 : 6 / (1 / (2 * (n : ℝ))) = 12 * (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; field_simp; ring
  have hlogpos : 0 ≤ Real.log (12 * (n : ℝ) ^ (1 : ℝ)) :=
    Real.log_nonneg (by rw [Real.rpow_one]; linarith)
  have hsqlog : Real.sqrt (Real.log (6 / (1 / (2 * (n : ℝ))))) ≤ (n : ℝ) ^ (b * γ / 2) := by
    rw [h12, show (n : ℝ) ^ (b * γ / 2) = Real.sqrt ((n : ℝ) ^ (b * γ)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hlog1
  have hlamm : lam n ^ (-ρx / 2) ≤ Real.sqrt (mtilde M (μ n) (lam n)) / Real.sqrt cm := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hcm0), show lam n ^ (-ρx / 2) = Real.sqrt (lam n ^ (-ρx)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le]; ring_nf, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp1 : (n : ℝ) ^ (-(b * γ) + b * γ / 2) ≤ (n : ℝ) ^ (-a0) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by rw [ha0]; linarith [min_le_left (b * γ / 2) (ε / 16)])
  have hp2 : (n : ℝ) ^ (3 * b - ε / 2) ≤ (n : ℝ) ^ (-a0) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by
      rw [ha0, hb]; linarith [min_le_right (b * γ / 2) (ε / 16)])
  have hlamp : 0 ≤ lam n ^ (-ρx / 2) := (Real.rpow_pos_of_pos hl0 _).le
  have hthr : thr ≤ K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n)) := by
    have t1 : Real.sqrt (Real.log (6 / (1 / (2 * (n : ℝ))))) *
        localWidth (SigmaU M (μ n) (lam n)) m ≤
        C2 * B0 * lam n ^ (-ρx / 2) * (n : ℝ) ^ (-a0) := by
      calc _ ≤ (n : ℝ) ^ (b * γ / 2) * (C2 * B0 * lam n ^ (-ρx / 2) * (n : ℝ) ^ (-(b * γ))) :=
            mul_le_mul hsqlog hA hsS0 (by positivity)
        _ = C2 * B0 * lam n ^ (-ρx / 2) * (n : ℝ) ^ (-(b * γ) + b * γ / 2) := by
            rw [Real.rpow_add hn0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)
    have t2 : a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / (1 / (2 * (n : ℝ)))) / Real.sqrt n ≤
        4 * Mt * Real.sqrt K * lam n ^ (-ρx / 2) * (n : ℝ) ^ (-a0) :=
      hB.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
    have hsm := hlamm
    have hP : 0 ≤ (n : ℝ) ^ (-a0) := (Real.rpow_pos_of_pos hn0 _).le
    calc thr ≤ C1 * ((C2 * B0 + 4 * Mt * Real.sqrt K) * lam n ^ (-ρx / 2) * (n : ℝ) ^ (-a0)) := by
          rw [hthr]; apply mul_le_mul_of_nonneg_left _ hC1.le; linarith
      _ ≤ C1 * ((C2 * B0 + 4 * Mt * Real.sqrt K + 1) *
            (Real.sqrt (mtilde M (μ n) (lam n)) / Real.sqrt cm) * (n : ℝ) ^ (-a0)) := by
          apply mul_le_mul_of_nonneg_left _ hC1.le
          apply mul_le_mul_of_nonneg_right _ hP
          apply mul_le_mul (by linarith) hsm hlamp (by positivity)
      _ = K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n)) := by
          rw [hK0]; field_simp
  set B : Set ((Fin n → Hx) × Hx) := {q | thr < ‖(Real.sqrt n)⁻¹ • ∑ i, q.1 i - q.2‖} with hBdef
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have hsub : {p : (Fin n → 𝒵 × 𝒳 × ℝ) × Hx | K0 * (n : ℝ) ^ (-a0) *
      Real.sqrt (mtilde M (μ n) (lam n)) <
      ‖(Real.sqrt n)⁻¹ • ∑ i, U M (μ n) (lam n) (p.1 i) - p.2‖} ⊆ {p | (f p.1, p.2) ∈ B} := by
    intro p hp
    simp only [Set.mem_setOf_eq, hBdef] at hp ⊢
    exact lt_of_le_of_lt hthr hp
  calc (π _).toReal ≤ (π {p | (f p.1, p.2) ∈ B}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = (π0 B).toReal := by rw [hπB B hBm]
    _ ≤ 1 / (2 * (n : ℝ)) := hπ0b
