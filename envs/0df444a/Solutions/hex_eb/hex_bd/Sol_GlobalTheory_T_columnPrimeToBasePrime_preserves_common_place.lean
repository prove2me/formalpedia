-- Prove2me | solution 1 for GlobalTheory.T.columnPrimeToBasePrime_preserves_common_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:02:08.025504+00:00
-- url     : https://prove2.me/submissions/2fe5f7ab-1e28-40c0-bab6-dc44a7d2d7e6

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlace
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_28.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlaceStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_a5.hex_21.Thm_GlobalTheory_TwU_seamP_under_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X), s.Ok → X.Ok → ∀ P Q : HeightOneSpectrum (𝓞 X.E), P.under (𝓞 X.F) = Q.under (𝓞 X.F) → (seamP s P).under (𝓞 D.host.F) = (seamP s Q).under (𝓞 D.host.F) := by
  first | exact @GlobalTheory.TwU.seamP_under_eq | exact GlobalTheory.TwU.seamP_under_eq | (intros; apply GlobalTheory.TwU.seamP_under_eq <;> assumption)
end _root_.GlobalTheory.T
