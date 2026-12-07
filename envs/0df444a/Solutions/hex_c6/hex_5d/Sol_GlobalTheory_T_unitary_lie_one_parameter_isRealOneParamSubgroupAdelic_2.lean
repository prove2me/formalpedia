-- Prove2me | solution 2 for GlobalTheory.T.unitary_lie_one_parameter_isRealOneParamSubgroupAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:39.541814+00:00
-- url     : https://prove2.me/submissions/79a40a27-eab7-4c36-a263-054ed31676d4

import Mathlib
import Definitions.hex_41.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieOneParameterIsRealOneParamSubgroupAdel
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_8b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieOneParameterIsRealOneParamSubgroupAdelStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_67.hex_7e.Thm_GlobalTheory_UAut_isRealLine_oneP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th GlobalTheory.UAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ), X ∈ lieAt V τ → GlobalTheory.SiegelSet.IsRealLine D.sp.cm.sig V.gram (oneP θ V τ X) := by
  first | exact @GlobalTheory.UAut.isRealLine_oneP | exact GlobalTheory.UAut.isRealLine_oneP | (intros; apply GlobalTheory.UAut.isRealLine_oneP <;> assumption)
end _root_.GlobalTheory.T
