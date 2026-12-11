-- Prove2me | Theorems.hex_26.hex_cb.Thm_GlobalTheory_EvExtend_exists_evOk
-- name    : GlobalTheory.EvExtend.exists_evOk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:40:23.308192+00:00
-- url     : https://prove2.me/theorems/26cb9799-c2bb-5538-9eb5-7f0c88483038
-- title:
--   Ev Extend: exists ev Ok
-- statement:
--   The Ev Extend construction uses the exists ev Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L92-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L92-L127

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_68.hex_3b.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlace
import Definitions.hex_a0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.EvExtend

theorem GlobalTheory.EvExtend.exists_evOk : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (l : ℕ) [Fact l.Prime]
    (i : E →+* PadicAlgCl l), ∃ ev : FiniteAdeleRing (𝓞 F) F ⊗[F] E →+* PadicAlgCl l, GlobalTheory.FrameOf.EvOk i ev := by sorry
