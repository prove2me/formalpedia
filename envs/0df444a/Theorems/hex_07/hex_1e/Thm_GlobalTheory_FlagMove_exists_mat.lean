-- Prove2me | Theorems.hex_07.hex_1e.Thm_GlobalTheory_FlagMove_exists_mat
-- name    : GlobalTheory.FlagMove.exists_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:58:55.278767+00:00
-- url     : https://prove2.me/theorems/071e87ed-c71d-5bc2-acb6-0cc717289eb0
-- title:
--   Flag Move: exists mat
-- statement:
--   The Flag Move construction uses the exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetTrans.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetTrans.lean#L129-L136

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_46.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedSections
import Definitions.hex_e7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangular
import Definitions.hex_9d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinates
import Definitions.hex_1e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixChangeOfFrame
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetTrans
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMove
open GlobalTheory.FlagCls GlobalTheory.TangentOrigin GlobalTheory.ShFam.Pad.Guard
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
  {K : Type} [CommRing K] {φ : c.F →+* K} {x : Sp K ⟶ Z.X} {τ : E →+* ℂ} {m : ℕ}
  {u u' : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)}

theorem GlobalTheory.FlagMove.exists_mat (hu : IsEigBasis Z φ x τ u) (hu' : IsEigBasis Z φ x τ u') {U : Matrix (Fin m) (Fin m) K}
    (hU : ∀ a, IsCombAtG Z.t x u' (U a) (u a)) {d' : Matrix (Fin m) (Fin m) K}
    {v : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)} (h : ∀ i, IsCombAtG Z.t x u' (d' i) (v i)) :
    ∃ d : Matrix (Fin m) (Fin m) K, (∀ i, IsCombAtG Z.t x u (d i) (v i)) ∧ d' = d * U := by sorry
