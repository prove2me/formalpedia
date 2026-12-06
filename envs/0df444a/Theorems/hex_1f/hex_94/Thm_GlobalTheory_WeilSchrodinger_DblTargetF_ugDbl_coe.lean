-- Prove2me | Theorems.hex_1f.hex_94.Thm_GlobalTheory_WeilSchrodinger_DblTargetF_ugDbl_coe
-- name    : GlobalTheory.WeilSchrodinger.DblTargetF.ugDbl_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:36.397599+00:00
-- url     : https://prove2.me/theorems/1f942f79-d033-56d6-af6e-090f8dbb01da
-- title:
--   Dbl Target F: ug Dbl coe
-- statement:
--   The Dbl Target F construction uses the ug Dbl coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReindexDblIncM.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReindexDblIncM.lean#L86-L88

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_7c.hex_b4.Thm_GlobalTheory_WeilSchrodinger_DblTarget_ugDbl_coe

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
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DblTargetF
open GlobalTheory.WeilSchrodinger.DblTarget
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilSchrodinger.DblTargetF.ugDbl_coe {σ : E →ₐ[F] E} {n : ℕ} {JT JA : Matrix (Fin n) (Fin n) E} (hA : JA = JTᵀ)
    (g : UG (cA σ) (dbl (incM F JA))) :
    (ugDbl hA g).1.1 = Matrix.reindex finSumFinEquiv finSumFinEquiv g.1.1 := by sorry
