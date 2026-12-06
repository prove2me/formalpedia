-- Prove2me | Theorems.hex_0d.hex_0a.Thm_GlobalTheory_PoleFactor_norm_completion_tensor_pos
-- name    : GlobalTheory.PoleFactor.norm_completion_tensor_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:44:29.468211+00:00
-- url     : https://prove2.me/theorems/0d0a0655-ce84-511d-a4db-f4c6d948a9c1
-- title:
--   Pole Factor: norm completion tensor pos
-- statement:
--   The Pole Factor construction uses the norm completion tensor pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameFirstColumnsNeZero.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameFirstColumnsNeZero.lean#L20-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_00.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvApply
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnsNeZero
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory.PoleFactor
noncomputable section
open GlobalTheory GlobalTheory.PoleFactor
open GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PoleFactor.norm_completion_tensor_pos {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (w : InfinitePlace F)
    (hr : w.IsReal) (y : w.Completion ⊗[F] E) :
    0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hr (Algebra.norm w.Completion y) ∧
      (y ≠ 0 → 0 < InfinitePlace.Completion.ringEquivRealOfIsReal hr (Algebra.norm w.Completion y)) := by sorry
