-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.compose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:37.053125+00:00
-- url     : https://prove2.me/submissions/9f5257ca-a233-425f-a9b9-a608eee83ee9

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_5b.hex_9b.Thm_Formalism_MainNotions_OrbitPlaces_chain_ge
import Theorems.hex_dd.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_base_map_mem_local_lattice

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
theorem _root_.solution (D : D7) (T : TwForms D) : ValuationComposition D T := by
  intro u μ w s h x hx
  refine ⟨fun hμ => ?_, fun hμ => ?_⟩
  · exact chain_ge (D.fm u) w s D.R.m (fun i hi => (h i hi).1 hμ) x hx
  · have hx' := base_map_mem_local_lattice T u μ w x hx
    obtain ⟨y, e, v⟩ := chain_ge (T.fm u μ) w s D.R.m (fun i hi => (h i hi).2 hμ) (T.e0 u μ x) hx'
    exact ⟨y, by rw [e, T.embed_mul_block_embedding]; rfl, v⟩
end Formalism.MainNotions.OrbitPlaces
