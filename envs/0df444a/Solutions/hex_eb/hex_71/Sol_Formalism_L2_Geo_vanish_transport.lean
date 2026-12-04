-- Prove2me | solution 1 for Formalism.L2.Geo.vanish_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:12.049011+00:00
-- url     : https://prove2.me/submissions/541d79a1-cc46-4154-8b7c-bb2557737538

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP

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
theorem _root_.solution (G : DV.Geo D.what₂.LL) {Y Y' : G.Var} (hY : Y = Y') {Δ : G.Dv Y} {Δ' : G.Dv Y'}
    (hΔ : HEq Δ Δ') {Z : G.Cl Y} {Z' : G.Cl Y'} (hZ : HEq Z Z') {f : G.Fn Y} (hf : G.vanishOn Y Δ f Z)
    {f' : G.Fn Y'} (hff : HEq f f') : G.vanishOn Y' Δ' f' Z' := by
  subst hY
  obtain rfl := eq_of_heq hΔ
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hff
  exact hf
end Formalism.L2.Geo
