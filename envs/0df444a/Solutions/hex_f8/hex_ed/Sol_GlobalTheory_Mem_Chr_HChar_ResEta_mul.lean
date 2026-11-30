-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.HChar.ResEta.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:41:02.531923+00:00
-- url     : https://prove2.me/submissions/3846c4db-201e-4930-a398-c917c68fcc5d

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_Mem_Chr_HChar_resFin_mul
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_resInf_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open GlobalTheory.Mem.Chr.HChar
namespace GlobalTheory.Mem.Chr.HChar
namespace ResEta
theorem _root_.solution {χ ξ : HChar L} (h : χ.ResEta F) (h' : ξ.TrivOn F) : (χ * ξ).ResEta F :=
  ⟨fun v k => by rw [resFin_mul, h.1, h'.1, mul_one], fun w k => by rw [resInf_mul, h.2, h'.2, mul_one]⟩
end ResEta
end GlobalTheory.Mem.Chr.HChar
