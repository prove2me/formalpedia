-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:49:52.130346+00:00
-- url     : https://prove2.me/submissions/164636ea-76ae-40a5-ab38-9c792ef6fb7e

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_58.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_lenAt_zero
import Theorems.hex_92.hex_ff.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_finPl_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec.Len
theorem _root_.solution (w a : slopeLatticeData.FinPl K) (h : a ≠ w) : Good V w a.1 0 := by
  refine ⟨slopeLatticeData.finPl_ne_bot a, fun Y _ _ => ?_⟩
  rw [mul_zero, Nat.cast_zero]
  have hnle : ¬ a.1 ≤ w.1 := fun hle => h (Subtype.ext (a.2.eq_of_le w.2.ne_top hle))
  obtain ⟨s, hsa, hsw⟩ := SetLike.not_le_iff_exists.1 hnle
  exact lenAt_zero w Y _ (fun y hy => ⟨s, hsw, Submodule.smul_mem_smul hsa hy⟩)
end Formalism.L2.GlobalTheoryTheory.FamRec.Len
