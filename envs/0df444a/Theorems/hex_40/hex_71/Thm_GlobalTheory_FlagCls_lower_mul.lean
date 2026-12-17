-- Prove2me | Theorems.hex_40.hex_71.Thm_GlobalTheory_FlagCls_lower_mul
-- name    : GlobalTheory.FlagCls.lower_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:58:23.516484+00:00
-- url     : https://prove2.me/theorems/40719a4d-2f40-5afa-bb2b-36a707788cdc
-- title:
--   Flag Cls: lower mul
-- statement:
--   The Flag Cls construction uses the lower mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixUniqueUpToTriangular.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixUniqueUpToTriangular.lean#L23-L27

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_6e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedSectionsStatement
import Definitions.hex_67.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinatesStatement
import Definitions.hex_e7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangular
import Theorems.hex_8d.hex_da.Thm_GlobalTheory_Reg_BorelGroupoid_lower_mul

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls

theorem GlobalTheory.FlagCls.lower_mul {r : ℕ} {K : Type} [CommRing K] {S T : Matrix (Fin r) (Fin r) K}
    (hS : ∀ i j, i < j → S i j = 0) (hT : ∀ i j, i < j → T i j = 0) : ∀ i j, i < j → (S * T) i j = 0 := by sorry
