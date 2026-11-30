-- Prove2me | solution 1 for GlobalTheory.ParAtCompare.parAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:25.165749+00:00
-- url     : https://prove2.me/submissions/047ec41d-dd64-4f20-b4e7-115124662e5d

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_ParAtCompare_parAt_levelAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.ParAtCompare
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (l : Level (hostOfRecord D))
    (hl : l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1) :
    Formalism.L2.Pj.parAt D hF hz hN l hl = HalfLevelCoefficients.parAt D hF hz hN l.Mb (isHalf_of_level D l hl) := by
  rw [← parAt_levelAt]
  congr 1
  exact (levelAt_Mb D l hl).symm
end GlobalTheory.ParAtCompare
