-- Prove2me | solution 1 for GlobalTheory.T.integral_tate_H2_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:51.631314+00:00
-- url     : https://prove2.me/submissions/b96494ff-49ca-4df0-bece-d1cca5d64bad

import Mathlib
import Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2TopStatement
import Theorems.hex_3b.hex_a4.Thm_GlobalTheory_IntTateTop_admH2_of_duality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.admH2 i := by
  first | exact @GlobalTheory.IntTateTop.admH2_of_duality | exact GlobalTheory.IntTateTop.admH2_of_duality | (intros; apply GlobalTheory.IntTateTop.admH2_of_duality <;> assumption)
end _root_.GlobalTheory.T
