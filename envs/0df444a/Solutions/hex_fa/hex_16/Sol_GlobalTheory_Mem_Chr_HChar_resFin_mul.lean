-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.HChar.resFin_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:10:51.528721+00:00
-- url     : https://prove2.me/submissions/8f096663-2ba6-4270-8269-f9aef9fe77a3

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_43.hex_49.Thm_GlobalTheory_Mem_Chr_HChar_resFin_apply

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
theorem _root_.solution (χ χ' : HChar L) (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) :
    (χ * χ').resFin v k = χ.resFin v k * χ'.resFin v k := by
  rw [resFin_apply, resFin_apply, resFin_apply, ← Finset.prod_mul_distrib]; rfl
end GlobalTheory.Mem.Chr.HChar
