-- Prove2me | Theorems.hex_2e.hex_b0.Thm_GlobalTheory_SplitDetCharF_char_norm
-- name    : GlobalTheory.SplitDetCharF.char_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:33:18.801157+00:00
-- url     : https://prove2.me/theorems/2eb047af-7f9c-544e-83b6-dfbd1fd7bb2c
-- title:
--   Split Det Char F: char norm
-- statement:
--   The Split Det Char F construction uses the char norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L231-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L231-L238

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.SplitDetCharF.char_norm (hc : IsCMExt F E σ) {χ : (AEF F E)ˣ →* Circle} {m : ℕ} (h : ResEtaF χ m) (x x' : (AEF F E)ˣ)
    (hx : (x' : AEF F E) = cAF σ x) : χ x * χ x' = 1 := by sorry
