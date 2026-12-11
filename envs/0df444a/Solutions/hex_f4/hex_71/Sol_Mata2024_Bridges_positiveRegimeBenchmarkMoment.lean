-- Prove2me | solution 1 for Mata2024.Bridges.positiveRegimeBenchmarkMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:38.375147+00:00
-- url     : https://prove2.me/submissions/afacb021-2062-47b6-90ff-453d63e0ee7f

import Theorems.hex_bb.hex_b1.Thm_Mata2024_Bridges_canonicalMeasurableBenchmarkCash
import Theorems.hex_1e.hex_c0.Thm_Mata2024_Bridges_levyPositiveBarrierBoundFromUnitMoment
import Theorems.hex_8f.hex_02.Thm_Mata2024_Bridges_positiveLegReflectionPath
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞, Measurable B ∧
      (∀ (T : ℝ≥0) X, IsCadlag X →
        ENNReal.ofReal (Rst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ)) ≤ B (T,X)) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0, (∫⁻ ω, B (T,fun t => M.X t ω) ∂P) ≤ C*(1+(T : ℝ≥0∞)) := by
  obtain ⟨G,hmG,hEq⟩ := Mata2024.Bridges.canonicalMeasurableBenchmarkCash a ha
  let k (T : ℝ≥0) := Nat.ceil (T : ℝ)
  let B (p : ℝ≥0×(ℝ≥0→ℝ)) := ENNReal.ofReal (G (k p.1,p.2))
  have hk : Measurable k := Nat.measurable_ceil.comp measurable_coe_nnreal_real
  have hmB : Measurable B := ENNReal.measurable_ofReal.comp
    (hmG.comp ((hk.comp measurable_fst).prodMk measurable_snd))
  refine ⟨B,hmB,?_,?_⟩
  · intro T X hX
    have H := Mata2024.Bridges.positiveLegReflectionPath X hX a 0 ha
    have hT : T ≤ (k T : ℝ≥0) := by exact_mod_cast Nat.le_ceil (T : ℝ)
    apply ENNReal.ofReal_le_ofReal
    change Rst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ) ≤ G (k T,X)
    rw [hEq (k T) X hX]
    simpa only [zero_add,NNReal.coe_natCast] using H.2.1 hT
  · obtain ⟨C,hC,hB⟩ := Mata2024.Bridges.levyPositiveBarrierBoundFromUnitMoment M hM a 0 ha
    let π := barrier M a 0
    have hπ := (Noba2021.reflection_exists P F M a 0 (Or.inl ha)).1
    have hCash : ∀ᵐ ω ∂P, ∀ T : ℕ, G (T,fun t => M.X t ω) = π.R T ω := by
      filter_upwards [M.levy.cadlag_ae,hπ.1.2.2,hπ.2] with ω hw hp hbar
      let X (s : ℝ≥0) := M.X s ω
      let y (s : ℝ) := if s < 0 then 0 else X s.toNNReal
      obtain ⟨L,R,hL,hR,hLR,hBand,hLs,hRs,_⟩ :=
        Noba2021.Bridges.policyBarrierPathBundle X _ _ a ha.le hp.1 hp.2.1 hp.2.2.1
          hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
          (by simpa only [reserve,zero_add] using hbar.1)
          (by simpa only [reserve,zero_add] using hbar.2.1)
          (by simpa only [reserve,zero_add] using hbar.2.2.1) hbar.2.2.2
      have hy : PathHyp y a := by
        simpa only [y,zero_add] using Noba2021.Bridges.initialAtomPathHyp X hw 0 a ha
      have HH := (Noba2021.Bridges.largerBandCanonicalMatch y a hy L R hL hR hBand hLs hRs).2
      intro T
      rw [hEq T (fun t => M.X t ω) hw]
      change Rst y a (T : ℝ) = π.R T ω
      rw [← HH]
      simpa only [NNReal.coe_natCast] using (hLR (T:ℝ≥0)).2
    let K := a/4 + C
    have hK : 0 ≤ K := add_nonneg (by positivity) hC
    refine ⟨ENNReal.ofReal K,ENNReal.ofReal_lt_top,fun T => ?_⟩
    have he : ∀ᵐ ω ∂P, B (T,fun t => M.X t ω) = ENNReal.ofReal (π.R (k T) ω) :=
      hCash.mono (fun ω h => congrArg ENNReal.ofReal (h (k T)))
    rw [lintegral_congr_ae he]
    have H := (hB (k T)).2
    have hK' : (k T : ℝ) ≤ (T : ℝ)+1 := (Nat.ceil_lt_add_one T.coe_nonneg).le
    apply H.trans
    have hi : |(0:ℝ)|+a/4+C*(k T:ℝ) ≤ K*(1+(T:ℝ)) := by
      dsimp [K]
      rw [abs_zero,zero_add]
      nlinarith [mul_le_mul_of_nonneg_left hK' hC,mul_nonneg (div_nonneg ha.le (by norm_num : (0:ℝ)≤4)) T.coe_nonneg]
    refine (ENNReal.ofReal_le_ofReal hi).trans_eq ?_
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add zero_le_one T.coe_nonneg,ENNReal.ofReal_one,ENNReal.ofReal_coe_nnreal]
