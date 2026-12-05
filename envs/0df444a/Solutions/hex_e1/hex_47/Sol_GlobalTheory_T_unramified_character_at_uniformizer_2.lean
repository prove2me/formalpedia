-- Prove2me | solution 2 for GlobalTheory.T.unramified_character_at_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:10:35.496067+00:00
-- url     : https://prove2.me/submissions/997857be-49d9-4bb0-86f6-f0e2b4ded250

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizer
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizerStatement
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_ChrWUnif_chrW_unifAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (χ : Chr F E) (v : Pl F) (t : E →ₐ[F] Fv F v), UnrAt χ (splitPrime t) → chrW χ t (unifAt v) = val χ (splitPrime t) := by
  first
  | exact (fun F E Field F NumberField F Field E NumberField E Algebra F E χ v t => (fun hh1 => (GlobalTheory.ChrWUnif.chrW_unifAt _ _ χ v t hh1)))
  | (intros; exact (fun F E Field F NumberField F Field E NumberField E Algebra F E χ v t => (fun hh1 => (GlobalTheory.ChrWUnif.chrW_unifAt _ _ χ v t hh1))))
  | (apply GlobalTheory.ChrWUnif.chrW_unifAt <;> first | assumption | infer_instance)
