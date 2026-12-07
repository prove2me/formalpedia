-- Prove2me | solution 2 for GlobalTheory.T.hecke_l_function_euler_product_convergent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:40.406171+00:00
-- url     : https://prove2.me/submissions/45cfa8a8-76ba-4ac4-baab-9aa86431197c

import Mathlib
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompatStatement
import Theorems.hex_1e.hex_7b.Thm_GlobalTheory_UnrEuler_hasProd_Lv_charL_of_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (T S₀ : Set (Pl F)), S₀ ⊆ T → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → w.under (𝓞 F) ∉ S₀ → ¬ UnrAt ν w) → ∀ s : ℂ, 1 < s.re → Converges (above E T) (charFam ν) s ∧ HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam ν) v.1 s) (charL ν S₀ s) := by
  first | exact @GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified | exact GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified | (intros; apply GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified <;> assumption)
end _root_.GlobalTheory.T
