-- Prove2me | Theorems.hex_03.hex_52.Thm_GlobalTheory_HeightShift_linSubst_smul
-- name    : GlobalTheory.HeightShift.linSubst_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:20.349419+00:00
-- url     : https://prove2.me/theorems/0352b36a-fb22-5f6e-a479-8a4d577a9ab8
-- title:
--   Height Shift: lin Subst smul
-- statement:
--   The Height Shift construction uses the lin Subst smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L12-L22

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_c1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormHeightExpSmul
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
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory ReciprocityTheory.MultiplicativeHeights
open GlobalTheory GlobalTheory.HeightShift

theorem GlobalTheory.HeightShift.linSubst_smul {R : Type} [CommRing R] {B N n m : ℕ} (s : R) (M : Matrix (Fin N) (Fin n) R)
    {g : MvPolynomial (Fin B × Fin N) R} (hg : g.IsHomogeneous m) :
    linSubst (s • M) g = C (s ^ m) * linSubst M g := by sorry
