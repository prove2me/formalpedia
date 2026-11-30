-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.base_map_mem_local_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:58.189927+00:00
-- url     : https://prove2.me/submissions/7aa4a57b-de47-48a6-be06-70c43424d0a8

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V)
    (hx2 : x ∈ locW D.what₂.places w ((D.fm u).lat 0).L) : T.e0 u μ x ∈ locW D.what₂.places w ((T.fm u μ).lat 0).L := by
  unfold locW at hx2 ⊢
  induction hx2 using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ((T.twist_preserves_base_lattice u μ x).1 hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subring.smul_def, map_smul]
    exact Submodule.smul_mem _ r hx
end Formalism.MainNotions.OrbitPlaces
