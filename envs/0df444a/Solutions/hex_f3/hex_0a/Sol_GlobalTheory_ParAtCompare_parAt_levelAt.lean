-- Prove2me | solution 1 for GlobalTheory.ParAtCompare.parAt_levelAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:52:12.235221+00:00
-- url     : https://prove2.me/submissions/669a8fe5-1786-4d9a-8ae4-36f211c10a39

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb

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
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (Mb : Ideal (𝓞 D.host.E))
    (h : HalfLevelCoefficients.IsHalf D Mb) :
    Formalism.L2.Pj.parAt D hF hz hN (HalfLevelCoefficients.levelAt D Mb h) (levelAt_spec D Mb h) = HalfLevelCoefficients.parAt D hF hz hN Mb h :=
  rfl
end GlobalTheory.ParAtCompare
