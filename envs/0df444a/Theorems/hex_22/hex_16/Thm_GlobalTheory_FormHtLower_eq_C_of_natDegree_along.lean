-- Prove2me | Theorems.hex_22.hex_16.Thm_GlobalTheory_FormHtLower_eq_C_of_natDegree_along
-- name    : GlobalTheory.FormHtLower.eq_C_of_natDegree_along
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:59:06.390618+00:00
-- url     : https://prove2.me/theorems/2216db66-cc86-5594-8349-b4c43019dd2e
-- title:
--   Form Ht Lower: eq C of nat Degree along
-- statement:
--   The Form Ht Lower construction uses the eq C of nat Degree along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L269-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L269-L297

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

theorem GlobalTheory.FormHtLower.eq_C_of_natDegree_along {K : Type} [Field K] [Infinite K] {B N n : ℕ} {w : Matrix (Fin N) (Fin n) K}
    (hw : Submodule.span K (Set.range w.col) = ⊤) {f : MvPolynomial (Fin B × Fin N) K}
    (h : ∀ b k, (along (inBlock b (w.col k)) f).natDegree = 0) : f = C (eval 0 f) := by sorry
