-- Prove2me | Theorems.hex_34.hex_58.Thm_WlocSk_PtD_coef_reprod
-- name    : WlocSk.PtD.coef_reprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:47:33.138546+00:00
-- url     : https://prove2.me/theorems/34589c6b-1462-41f4-bb9b-4fca2b0403ee
-- title:
--   Pt D: coef reprod
-- statement:
--   The Pt D construction uses the coef reprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L204-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L204-L222

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)}

theorem WlocSk.PtD.coef_reprod (hσ : IsURepOn (Gr k r) σ) {μ : Measure (Mt k r)} {w : H}
    {α : Mat k r → ℂ} {Ω : Set (Mat k r)} (hΩG : Ω ⊆ Gr k r) (hsupp : ∀ y, α y ≠ 0 → y ∈ Ω)
    (hint : Integrable (fun g : Mt k r => α (Matrix.of g) • σ (Matrix.of g) w) μ)
    (hrep : ∫ g, α (Matrix.of g) • σ (Matrix.of g) w ∂μ = w) (u : H) {y : Mat k r}
    (hy : y ∈ Gr k r) :
    ⟪u, σ y w⟫_ℂ = ∫ t, α (Matrix.of t) * ⟪u, σ (y * Matrix.of t) w⟫_ℂ ∂μ := by sorry
