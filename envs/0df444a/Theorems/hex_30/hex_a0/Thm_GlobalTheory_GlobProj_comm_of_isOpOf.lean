-- Prove2me | Theorems.hex_30.hex_a0.Thm_GlobalTheory_GlobProj_comm_of_isOpOf
-- name    : GlobalTheory.GlobProj.comm_of_isOpOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:50:42.668258+00:00
-- url     : https://prove2.me/theorems/30a0a0e2-49d8-58ef-bdd2-3dd490a22107
-- title:
--   Glob Proj: comm of is Op Of
-- statement:
--   The Glob Proj construction uses the comm of is Op Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L72-L83

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDeStatement
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjAbsHolds
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_ea.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GlobProj

theorem GlobalTheory.GlobProj.comm_of_isOpOf {G L : Type} [MeasurableSpace G] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {μ : Measure G} {π : G → (L →L[ℂ] L)} {φ : G → ℂ} {P E : L →L[ℂ] L} (hP : IsOpOf μ π φ P)
    (hE : ∀ x y : L, ⟪E x, y⟫_ℂ = ⟪x, E y⟫_ℂ) (hc : ∀ g, E.comp (π g) = (π g).comp E) (y : L) :
    P (E y) = E (P y) := by sorry
