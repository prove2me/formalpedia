-- Prove2me | solution 1 for Formalism.L2.Pj.kap_kapI_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:57:30.646687+00:00
-- url     : https://prove2.me/submissions/c6ea28a4-d9f4-4516-98a0-a32d69b725af

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_85.hex_ae.Thm_Formalism_L2_Pj_kap_kapI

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
variable {V : Type} [CommRing V]
namespace Formalism.L2.Pj
theorem _root_.solution {G : Over (Sp V)} (W : tEpsG (𝟙 (Sp V)) ⟶ G) : kapSat ≫ kapI ≫ W = W := by
  rw [← Category.assoc, kap_kapI, Category.id_comp]
end Formalism.L2.Pj
