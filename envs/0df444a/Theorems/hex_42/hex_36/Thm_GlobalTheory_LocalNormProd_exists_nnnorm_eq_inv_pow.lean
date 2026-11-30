-- Prove2me | Theorems.hex_42.hex_36.Thm_GlobalTheory_LocalNormProd_exists_nnnorm_eq_inv_pow
-- name    : GlobalTheory.LocalNormProd.exists_nnnorm_eq_inv_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:20.291126+00:00
-- url     : https://prove2.me/theorems/42361559-7059-52ed-ac1b-757ee12f017f
-- title:
--   Local Norm Prod: exists nnnorm eq inv pow
-- statement:
--   The Local Norm Prod construction uses the exists nnnorm eq inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L17-L23

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalNormProd.exists_nnnorm_eq_inv_pow (x : Fv F v) (hx : x ≠ 0) (h1 : ‖x‖₊ ≤ 1) :
    ∃ e : ℕ, ‖x‖₊ = ((Ideal.absNorm v.asIdeal : ℝ≥0) ^ e)⁻¹ := by sorry
