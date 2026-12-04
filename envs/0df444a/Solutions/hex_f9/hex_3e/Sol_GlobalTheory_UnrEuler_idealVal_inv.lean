-- Prove2me | solution 1 for GlobalTheory.UnrEuler.idealVal_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:38.140508+00:00
-- url     : https://prove2.me/submissions/9a65a705-0b94-4dac-aa84-296038f78b8b

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrEuler
theorem _root_.solution (ν : Chr F E) (I : FractionalIdeal (𝓞 E)⁰ E) : idealVal ν I⁻¹ = (idealVal ν I)⁻¹ := by
  unfold idealVal
  simp_rw [FractionalIdeal.count_inv, zpow_neg]
  exact finprod_inv_distrib _
end GlobalTheory.UnrEuler
