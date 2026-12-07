-- Prove2me | solution 2 for GlobalTheory.ThK.SplitInv.rt_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:38:40.708995+00:00
-- url     : https://prove2.me/submissions/42292e69-be8f-431d-be5d-ed567e35c507

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
theorem solution {H : Type} [Group H] (k : H) (φ ψ : H → ℂ) : rt k (φ - ψ) = rt k φ - rt k ψ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
