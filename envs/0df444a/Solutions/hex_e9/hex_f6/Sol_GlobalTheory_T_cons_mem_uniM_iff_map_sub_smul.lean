-- Prove2me | solution 1 for GlobalTheory.T.cons_mem_uniM_iff_map_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:04:00.705858+00:00
-- url     : https://prove2.me/submissions/ec0a1ceb-5775-45b5-9949-da15262e518d

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_12.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ConsMemUniMIffMapSubSmul
import Theorems.hex_28.hex_bc.Thm_GlobalTheory_UniModVec_mem_uniM_iff_nat
import Theorems.hex_b7.hex_0c.Thm_GlobalTheory_UniModVec_cons_mem_uniM_iff_map_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) (v : M), φ v = 1 → ∀ l : List M, (v :: l) ∈ uniM R M ↔ l.map (fun x => x - φ x • v) ∈ uniM R M := by
  first
  | exact @GlobalTheory.UniModVec.cons_mem_uniM_iff_map_proj
  | exact @GlobalTheory.UniModVec.mem_uniM_iff_nat
end _root_.GlobalTheory.T
