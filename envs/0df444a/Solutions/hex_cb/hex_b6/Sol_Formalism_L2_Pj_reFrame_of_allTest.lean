-- Prove2me | solution 1 for Formalism.L2.Pj.reFrame_of_allTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:26.052029+00:00
-- url     : https://prove2.me/submissions/b3fab36a-9702-4e47-8e7a-d13b0627fd4c

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_83.hex_5a.Thm_Formalism_L2_Pj_tanLin
import Theorems.hex_ad.hex_97.Thm_Formalism_L2_Pj_intRebase_of
import Theorems.hex_df.hex_0c.Thm_Formalism_L2_Pj_reFrame_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (hA : AllTest Xo c) : ReFrame Xo c := reFrame_of (tanLin Xo) (intRebase_of hA)
end Formalism.L2.Pj
