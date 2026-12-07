-- Prove2me | solution 1 for GlobalTheory.T.local_factor_schwartz_bruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:09.314841+00:00
-- url     : https://prove2.me/submissions/9cc7119a-ec33-412c-80d8-70e49f972b94

import Mathlib
import Definitions.hex_92.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhat
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhatStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_bb.hex_3b.Thm_GlobalTheory_SliceSB_mem_SB_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (v : Pl F) (φ : (κ → Fv F v) → ℂ) (r : (κ → AF F) → ℂ),
    Rest (evFin F v) φ r → r ≠ 0 → φ ∈ SB (κ → Fv F v) := by
  first | exact @GlobalTheory.SliceSB.mem_SB_of_rest | exact GlobalTheory.SliceSB.mem_SB_of_rest | (intros; apply GlobalTheory.SliceSB.mem_SB_of_rest <;> assumption)
end _root_.GlobalTheory.T
