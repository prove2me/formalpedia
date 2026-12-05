-- Prove2me | solution 1 for GlobalTheory.T.chi_one_away_from_type
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:32:39.024576+00:00
-- url     : https://prove2.me/submissions/a8b1ac80-8a1b-4264-b3de-198b86b4b778

import Mathlib
import Definitions.hex_6a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOneAwayFromType
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOneAwayFromTypeStatement
import Theorems.hex_ad.hex_ae.Thm_GlobalTheory_ChiOneNoPt_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.FontaineBcris → ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.BlockCharParam D → GlobalTheory.HubX.MuUnr D → ∀ i : D.nd.Loc, D.nd.l i ∉ TwistedPlaces.gset D → GlobalTheory.PtCore.ChiOneE D i := by
  first | exact @GlobalTheory.ChiOneNoPt.main | exact GlobalTheory.ChiOneNoPt.main | (intros; apply GlobalTheory.ChiOneNoPt.main <;> assumption)
