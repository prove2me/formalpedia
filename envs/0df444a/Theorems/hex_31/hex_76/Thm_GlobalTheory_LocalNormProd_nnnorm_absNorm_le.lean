-- Prove2me | Theorems.hex_31.hex_76.Thm_GlobalTheory_LocalNormProd_nnnorm_absNorm_le
-- name    : GlobalTheory.LocalNormProd.nnnorm_absNorm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:54.53714+00:00
-- url     : https://prove2.me/theorems/3176fff4-f855-5202-80bf-c8e9b1a3341b
-- title:
--   Local Norm Prod: nnnorm abs Norm le
-- statement:
--   The Local Norm Prod construction uses the nnnorm abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L33-L44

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

theorem GlobalTheory.LocalNormProd.nnnorm_absNorm_le :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : Fv F v)‖₊ ≤ (Ideal.absNorm v.asIdeal : ℝ≥0)⁻¹ := by sorry
