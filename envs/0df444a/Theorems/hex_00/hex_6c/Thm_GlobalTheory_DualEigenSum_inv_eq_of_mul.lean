-- Prove2me | Theorems.hex_00.hex_6c.Thm_GlobalTheory_DualEigenSum_inv_eq_of_mul
-- name    : GlobalTheory.DualEigenSum.inv_eq_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:29.445694+00:00
-- url     : https://prove2.me/theorems/006cab42-d889-53e3-a47f-0223886c40f2
-- title:
--   Dual Eigen Sum: inv eq of mul
-- statement:
--   The Dual Eigen Sum construction uses the inv eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualGramHermitianFrame.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualGramHermitianFrame.lean#L15-L23

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_90.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualGramHermitianFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualEigenSum

theorem GlobalTheory.DualEigenSum.inv_eq_of_mul {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (h : Fintype.card m = Fintype.card n) (E : Matrix m m ℂ) (Zb : Matrix m n ℂ)
    (A : Matrix n n ℂ) (Zt : Matrix n m ℂ) (hE : E * (Zb * A * Zt) = 1) :
    A⁻¹ = Zt * E * Zb := by sorry
