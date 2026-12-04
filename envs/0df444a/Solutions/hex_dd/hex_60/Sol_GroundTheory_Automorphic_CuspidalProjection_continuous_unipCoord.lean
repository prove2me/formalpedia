-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.continuous_unipCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:30:01.946782+00:00
-- url     : https://prove2.me/submissions/dfe1845c-844a-4555-90a9-8e327ecb0f53

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Theorems.hex_79.hex_05.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_compAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution : Continuous (unipCoord (K := K) (n := n) (r := r) v) := by
  refine continuous_pi fun p => ?_
  have h : Continuous fun g : GL (Fin n) (v.adicCompletion K) =>
      (g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) p.1.1 p.1.2 :=
    Units.continuous_val.matrix_elem p.1.1 p.1.2
  exact h.comp ((continuous_compAt v).comp continuous_subtype_val)
end GroundTheory.Automorphic.CuspidalProjection
