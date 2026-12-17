-- Prove2me | Theorems.hex_48.hex_a3.Thm_GlobalTheory_ArLieBase_MaxMinor_mul_mul_eq_smul_of_field
-- name    : GlobalTheory.ArLieBase.MaxMinor.mul_mul_eq_smul_of_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:16.345485+00:00
-- url     : https://prove2.me/theorems/48a37011-2174-5e68-a9fe-2de836d8e72f
-- title:
--   Max Minor: mul mul eq smul of field
-- statement:
--   The Max Minor construction uses the mul mul eq smul of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L62-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L62-L88

import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.MaxMinor
open Matrix Polynomial

theorem GlobalTheory.ArLieBase.MaxMinor.mul_mul_eq_smul_of_field : ∀ (K : Type) [Field K] (g r : ℕ) (D N : K) (P : Matrix (Fin g) (Fin g) K)
    (U : Matrix (Fin g) (Fin r) K) (Z : Matrix (Fin r) (Fin g) K), D ≠ 0 → N ≠ 0 → P * P = D • P → P.rank = r →
    P * U = D • U → Z * U = N • (1 : Matrix (Fin r) (Fin r) K) → U * Z * P = N • P := by sorry
