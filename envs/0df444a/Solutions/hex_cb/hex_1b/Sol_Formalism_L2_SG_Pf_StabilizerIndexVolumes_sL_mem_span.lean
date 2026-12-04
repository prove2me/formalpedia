-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.sL_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:11.671044+00:00
-- url     : https://prove2.me/submissions/5438bd2a-49d8-4d85-9624-618b76d17d4e

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Theorems.hex_00.hex_a1.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  {F : Formalism.MainNotions.S.FlagG S r T} {F' : Formalism.MainNotions.S.FlagG S r T'} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (X : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E) {v : S.V}
    (hv : v ∈ Submodule.span E (Set.range (gg F F'))) : sL (gg F F') X v ∈ Submodule.span E (Set.range (gg F F')) := by
  rw [← sub_add_cancel (sL (gg F F') X v) v, sL_sub]
  refine add_mem (add_mem (sum_mem fun b _ => ?_) (sum_mem fun b _ => ?_)) hv
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl b, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
