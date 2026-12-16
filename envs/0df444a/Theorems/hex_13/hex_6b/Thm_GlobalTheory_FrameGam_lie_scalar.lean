-- Prove2me | Theorems.hex_13.hex_6b.Thm_GlobalTheory_FrameGam_lie_scalar
-- name    : GlobalTheory.FrameGam.lie_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:37.846428+00:00
-- url     : https://prove2.me/theorems/136ba8c9-36d4-5d31-b30d-304ec6e15d1e
-- title:
--   Frame Gam: lie scalar
-- statement:
--   The Frame Gam construction uses the lie scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupAction.lean#L102-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupAction.lean#L102-L248

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_5c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrame
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelationStatement
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateStatement
import Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateConjStatement
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixOfLatticeEndomorphismStatement
import Definitions.hex_4d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreservedStatement
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalarStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_ba.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_dom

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameGam
open GlobalTheory.PeriodTorus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.FrameGam.lie_scalar (U : Formalism.L2.PjFree.Unf Xo c σ r) (hU : Formalism.L2.PjFree.IsUnf U) (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hrel : ∀ τ, Formalism.L2.PjFree.relab c σ τ = τ)
    (k : U.Comp) {g₀ : GL (Fin r) E} (hg : g₀ ∈ (U.X k).Γ) (hr : 0 < r) :
    ∃ ρ : (E →+* ℂ) → ℂ, (∀ τ, ‖ρ τ‖ = 1) ∧ ∀ (x : (U.X k).dom) τ (i : Fin (Dw.mult τ)),
      IsCombAt (S := CAt σ) (U.un k ⟨lact g₀ x.1, KU.lact_dom _ hg x.2⟩).x
        ((U.un k ⟨lact g₀ x.1, KU.lact_dom _ hg x.2⟩).u τ) (Pi.single i (ρ τ)) ((U.un k x).u τ i) := by sorry
