-- Prove2me | solution 1 for GlobalTheory.RestAnyFactor.singleV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:04.569332+00:00
-- url     : https://prove2.me/submissions/3e65cf97-6d94-4546-8955-47fdd89f58d6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
import Theorems.hex_67.hex_96.Thm_GlobalTheory_RestAnyFactor_singleV_self
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_RestAnyFactor_singleV_ne
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_65.hex_09.Thm_GlobalTheory_StdDual_singleV_self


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
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RestAnyFactor
theorem _root_.solution (v : Pl F) (s t : Fv F v) : singleV F v (s + t) = singleV F v s + singleV F v t := by
  refine RestrictedProduct.ext _ _ fun w => ?_
  show (singleV F v (s + t)) w = (singleV F v s) w + (singleV F v t) w
  by_cases h : w = v
  · subst h; rw [singleV_self, singleV_self, singleV_self]
  · rw [singleV_ne h, singleV_ne h, singleV_ne h, add_zero]
end GlobalTheory.RestAnyFactor
