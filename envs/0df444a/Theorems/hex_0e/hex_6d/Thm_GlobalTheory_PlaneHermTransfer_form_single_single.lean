-- Prove2me | Theorems.hex_0e.hex_6d.Thm_GlobalTheory_PlaneHermTransfer_form_single_single
-- name    : GlobalTheory.PlaneHermTransfer.form_single_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:19.609473+00:00
-- url     : https://prove2.me/theorems/0e6dc267-b0d6-5d2e-97c7-4e23b4aec5d9
-- title:
--   Plane Herm Transfer: form single single
-- statement:
--   The Plane Herm Transfer construction uses the form single single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSingleSingle.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSingleSingle.lean#L58-L60

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_4a.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormSingleSingle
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory GlobalTheory.PlaneHermTransfer
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.PlaneHermTransfer.form_single_single (σ : E →ₐ[F] E) {m : ℕ} (J : Matrix (Fin m) (Fin m) E)
    (j k : Fin m) : form σ J (Pi.single j 1) (Pi.single k 1) = J j k := by sorry
