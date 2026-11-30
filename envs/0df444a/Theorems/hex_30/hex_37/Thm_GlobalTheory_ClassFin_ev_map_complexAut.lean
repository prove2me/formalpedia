-- Prove2me | Theorems.hex_30.hex_37.Thm_GlobalTheory_ClassFin_ev_map_complexAut
-- name    : GlobalTheory.ClassFin.ev_map_complexAut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:12:56.894434+00:00
-- url     : https://prove2.me/theorems/3037daae-86b7-5913-bfeb-e881754a3209
-- title:
--   Class Fin: ev map complex Aut
-- statement:
--   The Class Fin construction uses the ev map complex Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsQGroupWeilRestriction.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsQGroupWeilRestriction.lean#L12-L18

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalEquationsWeilRestrictionStatement
import Definitions.hex_50.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHomStatement
import Definitions.hex_05.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRatZariskiClosurePointsIffOfIsReducedStatement
import Definitions.hex_14.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQGroupWeilRestriction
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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.ev_map_complexAut {ι : Type} (f : MvPolynomial (ι × ι) ℚ)
    (g : Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) : ev f (g.map σ) = σ (ev f g) := by sorry
