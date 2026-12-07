-- Prove2me | Theorems.hex_1f.hex_1b.Thm_GlobalTheory_ThKUTr_cmConj_fixed
-- name    : GlobalTheory.ThKUTr.cmConj_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:17:39.032607+00:00
-- url     : https://prove2.me/theorems/1f1b7b3c-972e-5079-a6b4-4880df2f81b0
-- title:
--   Th KUTr: cm Conj fixed
-- statement:
--   The Th KUTr construction uses the cm Conj fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCmData.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCmData.lean#L20-L35

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr

theorem GlobalTheory.ThKUTr.cmConj_fixed {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (a : E) : σ a = a ↔ a ∈ (algebraMap F E).range := by sorry
