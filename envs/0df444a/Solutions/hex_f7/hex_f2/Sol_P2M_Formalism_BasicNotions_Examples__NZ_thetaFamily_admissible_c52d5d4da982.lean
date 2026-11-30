-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_c52d5d4da982
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:04.065133+00:00
-- url     : https://prove2.me/submissions/33cc002d-02ee-406d-9652-a1f4bf0c0d26

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_89.hex_8a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_one_2314c3033d0d
import Theorems.hex_09.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_two_959026b380ba
import Theorems.hex_9b.hex_2e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_three_8d1232dbae4c
import Theorems.hex_32.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_four_98228fac3758
import Theorems.hex_bf.hex_e2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_five_178869869806
import Theorems.hex_ed.hex_1a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_six_47b8b47fe21a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Formalism.MainNotions.CayleySignature.AdmS D (thetaG D) :=
  ⟨thetaFamily_admissible_one D, thetaFamily_admissible_two D, thetaFamily_admissible_three D, thetaFamily_admissible_four D, thetaFamily_admissible_five D, thetaFamily_admissible_six D⟩
end Formalism.BasicNotions.Examples₂.NZ
