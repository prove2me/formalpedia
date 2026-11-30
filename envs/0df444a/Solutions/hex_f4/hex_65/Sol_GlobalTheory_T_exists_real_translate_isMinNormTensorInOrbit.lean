-- Prove2me | solution 1 for GlobalTheory.T.exists_real_translate_isMinNormTensorInOrbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:16:55.415481+00:00
-- url     : https://prove2.me/submissions/8db7a8f8-a9c2-4cf8-8a2e-b53e0531b099

import Mathlib
import Definitions.hex_d5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbit
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_cb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbitStatement
import Theorems.hex_aa.hex_a2.Thm_GlobalTheory_ClassFin_exists_real_translate_isMinVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℝ), (∃ w ∈ orb d (fun k => (t k : ℂ)), IsMinVec d w) → ∃ g : Matrix ι ι ℝ, g.det = 1 ∧ IsMinVec d (act d (fun k => (t k : ℂ)) (g.map (fun r : ℝ => (r : ℂ)))) := by
  first | exact @GlobalTheory.ClassFin.exists_real_translate_isMinVec | exact GlobalTheory.ClassFin.exists_real_translate_isMinVec | (intros; apply GlobalTheory.ClassFin.exists_real_translate_isMinVec <;> assumption)
end _root_.GlobalTheory.T
