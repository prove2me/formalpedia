-- Prove2me | solution 1 for GlobalTheory.SchwartzTranslate.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:22:16.278486+00:00
-- url     : https://prove2.me/submissions/ce41e495-b4c0-430b-8368-321e13b8802f

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Theorems.hex_48.hex_b3.Thm_GlobalTheory_SchwartzTranslate_schA_translate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.SchwartzTranslate
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : κ → AF F), ∀ φ ∈ schA F κ,
    (fun x => φ (x + a)) ∈ schA F κ := by
  intro F _ _ κ _ a φ hφ
  exact GlobalTheory.SchwartzTranslate.schA_translate F a hφ
