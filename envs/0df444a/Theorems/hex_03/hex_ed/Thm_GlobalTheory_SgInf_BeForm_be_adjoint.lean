-- Prove2me | Theorems.hex_03.hex_ed.Thm_GlobalTheory_SgInf_BeForm_be_adjoint
-- name    : GlobalTheory.SgInf.BeForm.be_adjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:58.955595+00:00
-- url     : https://prove2.me/theorems/03edc81b-cb1d-54cd-8582-975c21868d1a
-- title:
--   Be Form: be adjoint
-- statement:
--   The Be Form construction uses the be adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormConvergesEquivariantHermitian.lean#L196-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormConvergesEquivariantHermitian.lean#L196-L213

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
variable {S : Set (Mat k r)} {σ : Mat k r → (H →L[ℂ] H)} {P : Mat k r → (Wp →L[ℂ] Wp)}
  {μ : Measure (Mt k r)} {a : ℝ}

theorem GlobalTheory.SgInf.BeForm.be_adjoint (hS : IsClosedSub k r S) (hσ : IsURepOn (GG k r) σ)
    (hPa : ∀ s ∈ S, ContinuousLinearMap.adjoint (P s) = P s⁻¹)
    (hμ : IsHaarOn S μ) (hU : IsUnimod S μ) {u u' : H} (hI : Integrable (bint σ P u u') μ)
    (hI' : Integrable (bint σ P u' u) μ) :
    ContinuousLinearMap.adjoint (∫ s, bint σ P u u' s ∂μ) = ∫ s, bint σ P u' u s ∂μ := by sorry
