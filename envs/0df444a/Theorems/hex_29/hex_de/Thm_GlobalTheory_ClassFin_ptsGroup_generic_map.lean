-- Prove2me | Theorems.hex_29.hex_de.Thm_GlobalTheory_ClassFin_ptsGroup_generic_map
-- name    : GlobalTheory.ClassFin.ptsGroup_generic_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:33:05.091013+00:00
-- url     : https://prove2.me/theorems/29de34dc-5e65-47fc-a6cb-58cd25fb64c1
-- title:
--   Class Fin: pts Group generic map
-- statement:
--   The Class Fin construction uses the pts Group generic map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosurePointsIsGroup.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosurePointsIsGroup.lean#L21-L24

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.ptsGroup_generic_map {R : Type} [CommRing R] [Algebra ℚ R] (g : Matrix ι ι R) :
    (Matrix.mvPolynomialX ι ι ℚ).map (MvPolynomial.aeval (R := ℚ) (fun ij : ι × ι => g ij.1 ij.2)) = g := by sorry
