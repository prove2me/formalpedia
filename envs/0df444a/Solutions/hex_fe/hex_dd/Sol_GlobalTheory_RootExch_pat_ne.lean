-- Prove2me | solution 1 for GlobalTheory.RootExch.pat_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:31.765751+00:00
-- url     : https://prove2.me/submissions/d44ec2ec-cb2a-4f6d-bac6-28ec568b628b

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.RootExch
theorem _root_.solution {Φ : Fin N → Fin N → Prop} {M : Mt g N} (hM : InPat Φ M) {a b : Fin N} (h : M a b ≠ 0) :
    a = b ∨ Φ a b := by
  by_contra hc
  push Not at hc
  exact h (by rw [hM a b hc.2, Matrix.one_apply_ne hc.1])
end GlobalTheory.RootExch
