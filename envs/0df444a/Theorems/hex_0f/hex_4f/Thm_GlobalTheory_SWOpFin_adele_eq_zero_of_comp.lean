-- Prove2me | Theorems.hex_0f.hex_4f.Thm_GlobalTheory_SWOpFin_adele_eq_zero_of_comp
-- name    : GlobalTheory.SWOpFin.adele_eq_zero_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:25:10.129201+00:00
-- url     : https://prove2.me/theorems/0f4f29d9-eba6-546b-89cc-386b09003d44
-- title:
--   SWOp Fin: adele eq zero of comp
-- statement:
--   The SWOp Fin construction uses the adele eq zero of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleEqZeroOfComp.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleEqZeroOfComp.lean#L16-L18

import Mathlib
import Definitions.hex_be.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocMInvMul
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_a6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleEqZeroOfComp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit GlobalTheory.SWWeil GlobalTheory.SWACase GlobalTheory.SWLow GlobalTheory.SWMidF GlobalTheory.SWOpCase GlobalTheory.SWOpFin
open GlobalTheory GlobalTheory.SWOpFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SWOpFin.adele_eq_zero_of_comp {c : AF F} (hf : ∀ v, evFin F v c = 0) (hi : ∀ w, evInf F w c = 0) : c = 0 := by sorry
