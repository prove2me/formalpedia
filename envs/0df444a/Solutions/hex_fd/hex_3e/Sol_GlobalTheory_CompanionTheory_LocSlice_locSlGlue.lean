-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocSlice.locSlGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:37:42.971649+00:00
-- url     : https://prove2.me/submissions/a919e770-68e8-41cf-8a65-d73addcc3107

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_05.hex_6a.Thm_GlobalTheory_CompanionTheory_LocSlice_loc_first
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_CompanionTheory_LocSlice_loc_second

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LocSlice
theorem _root_.solution : PositivityTheory.Rg.BcB.E.E3.LocSlGlue := by
  intro hT hM hI E _ _ _ a b D K F hF hinv hW
  exact ⟨fun hfd y μ hμ => loc_first hT hM hI D K F hF hinv hW hfd y μ hμ,
    fun hfd x μ hμ => loc_second hT hM hI D K F hF hinv hW hfd x μ hμ⟩
end GlobalTheory.CompanionTheory.LocSlice
