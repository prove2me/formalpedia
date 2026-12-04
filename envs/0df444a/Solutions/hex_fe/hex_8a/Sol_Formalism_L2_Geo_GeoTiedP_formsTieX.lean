-- Prove2me | solution 1 for Formalism.L2.Geo.GeoTiedP.formsTieX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:49.73849+00:00
-- url     : https://prove2.me/submissions/cf354490-06aa-46c3-bf61-98e1ca324790

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Theorems.hex_7f.hex_83.Thm_Formalism_L2_Geo_formsTieX_of_cusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace Formalism.L2.Geo
namespace GeoTiedP
theorem _root_.solution {X : DivX D} {inK : X.Lev → ℕ → Prop} (h : GeoTiedP X inK) :
    ∃ (F : ShimFam D X.geo X.Lev) (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
      FormsTieX X F eC := by
  obtain ⟨F, ePl, eC, hT, -, hC, -, -⟩ := h
  exact ⟨F, eC, formsTieX_of_cusp X F ePl eC hT hC⟩
end GeoTiedP
end Formalism.L2.Geo
