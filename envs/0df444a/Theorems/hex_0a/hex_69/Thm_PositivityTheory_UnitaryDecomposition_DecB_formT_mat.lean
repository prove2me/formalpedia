-- Prove2me | Theorems.hex_0a.hex_69.Thm_PositivityTheory_UnitaryDecomposition_DecB_formT_mat
-- name    : PositivityTheory.UnitaryDecomposition.DecB.formT_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:04:15.552159+00:00
-- url     : https://prove2.me/theorems/0a69d51d-194f-5daf-b4c5-aec2d410526f
-- title:
--   Dec B: form T mat
-- statement:
--   The Dec B construction uses the form T mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L29-L50

import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_c0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransport
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_T_CasimirDiagonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem PositivityTheory.UnitaryDecomposition.DecB.formT_mat (ε : Fin m → Bool) (A : Matrix (Fin m) (Fin m) ℂ) (hA : A * Jm ε * Aᴴ = Jm ε) (y x : Fin m → H) :
    formT ε (fun c => ∑ d, A d c • y d) (fun c => ∑ d, A d c • x d) = formT ε y x := by sorry
