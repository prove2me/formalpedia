-- Prove2me | Theorems.hex_1a.hex_6e.Thm_GlobalTheory_FormHtLower_linSubst_coeff_along
-- name    : GlobalTheory.FormHtLower.linSubst_coeff_along
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:53.437759+00:00
-- url     : https://prove2.me/theorems/1a6e3d21-0de2-5416-ab11-e00d6af92063
-- title:
--   Form Ht Lower: lin Subst coeff along
-- statement:
--   The Form Ht Lower construction uses the lin Subst coeff along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L191-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L191-L214

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory GlobalTheory.ChowHt
open GlobalTheory GlobalTheory.FormHtLower
variable {R : Type} [CommRing R] {ι : Type}
variable {B N n : ℕ}

theorem GlobalTheory.FormHtLower.linSubst_coeff_along (w : Matrix (Fin N) (Fin n) R) (b : Fin B) (k : Fin n)
    (f : MvPolynomial (Fin B × Fin N) R) (j : ℕ) :
    linSubst w ((along (inBlock b (w.col k)) f).coeff j) =
      (along (inBlock b (Pi.single k 1)) (linSubst w f)).coeff j := by sorry
