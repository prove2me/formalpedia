-- Prove2me | Theorems.hex_37.hex_65.Thm_GlobalTheory_VdmFibre_vdm_alt
-- name    : GlobalTheory.VdmFibre.vdm_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:19:33.561516+00:00
-- url     : https://prove2.me/theorems/37654c16-96de-5b28-8225-a25d5281e81c
-- title:
--   Vdm Fibre: vdm alt
-- statement:
--   The Vdm Fibre construction uses the vdm alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L135-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L135-L157

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.vdm_alt {R : Type} [CommRing R] (n : ℕ) (v : Fin n → R) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ a : Fin n, (-v (σ a)) ^ (n - 1 - (a : ℕ)) =
      ∏ a : Fin n, ∏ b : Fin n, if a < b then v b - v a else 1 := by sorry
