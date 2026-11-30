-- Prove2me | Theorems.hex_00.hex_01.Thm_GlobalTheory_InvDecay_ext_symm
-- name    : GlobalTheory.InvDecay.ext_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:25:07.129135+00:00
-- url     : https://prove2.me/theorems/00018e92-6c51-5eb9-9171-a8dbfb3cf9ed
-- title:
--   Inv Decay: ext symm
-- statement:
--   The Inv Decay construction uses the ext symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L15-L23

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvDecay.ext_symm (y : mixedEmbedding.mixedSpace F) (w : InfinitePlace F) :
    InfinitePlace.Completion.extensionEmbedding w ((eM F).symm y w) =
      if h : w.IsReal then (y.1 ⟨w, h⟩ : ℂ) else y.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ := by sorry
