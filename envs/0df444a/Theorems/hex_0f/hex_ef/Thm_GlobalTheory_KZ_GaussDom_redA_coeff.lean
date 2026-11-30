-- Prove2me | Theorems.hex_0f.hex_ef.Thm_GlobalTheory_KZ_GaussDom_redA_coeff
-- name    : GlobalTheory.KZ.GaussDom.redA_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:29.127707+00:00
-- url     : https://prove2.me/theorems/0fef61f0-46a0-506d-8967-4451a251e00e
-- title:
--   Gauss Dom: red A coeff
-- statement:
--   The Gauss Dom construction uses the red A coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L69-L77

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
variable {K : Type} [Field K] [Algebra Ω K] (e : K →ₐ[Ω] HahnSeries ℚ Ω)

theorem GlobalTheory.KZ.GaussDom.redA_coeff (f : intA V e) (r : ℚ) :
    (redA V e f).coeff r = IsLocalRing.residue V ⟨(e f).coeff r, (mem_intA V e f).1 f.2 r⟩ := by sorry
