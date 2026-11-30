-- Prove2me | Theorems.hex_33.hex_1b.Thm_WlocSk_AK_conv_of
-- name    : WlocSk.AK.conv_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:39:38.181166+00:00
-- url     : https://prove2.me/theorems/331be5ad-58f6-5125-b5b8-57a05ebac0c8
-- title:
--   AK: conv of
-- statement:
--   The AK construction uses the conv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AKindR.lean#L193-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AKindR.lean#L193-L224

import Definitions.hex_76.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_RepresentationContinuous
import Definitions.hex_73.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AKindR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.AK
open WlocSk WlocSk.PtD Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}

theorem WlocSk.AK.conv_of (hSG : SigmaG) (hS : SGrp) (hAB : ABound)
    {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
    {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
    [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
    {μG μS ν μW μN : Measure (Mt k r)} (hH : Hyp k r z c u v b σ π w μG μS ν μW μN)
    (hR : Formalism.L2.SG.HCReprodM.HCReprodDSm) (hCW : CoefWeightedLoc) {x₀ : Mat k r} (hx₀ : x₀ ∈ Gr k r)
    (ξ : Vp) {β : Mat k r → ℂ} (hβm : AEStronglyMeasurable (fun g : Mt k r => β (Matrix.of g)) μG)
    (hβw : ∫⁻ g, ‖β (Matrix.of g)‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μG < ⊤)
    (hβi : Integrable (fun g : Mt k r => β (Matrix.of g) • σ (Matrix.of g) w) μG)
    (hβr : ∫ g, β (Matrix.of g) • σ (Matrix.of g) w ∂μG = w) {x : Mat k r} (hx : x ∈ Gr k r) :
    Integrable (fun g : Mt k r => β (Matrix.of g) • (Af z c σ π μW μN w x₀ ξ) (x * Matrix.of g)) μG ∧
      rconv μG β (Af z c σ π μW μN w x₀ ξ) x = (Af z c σ π μW μN w x₀ ξ) x := by sorry
