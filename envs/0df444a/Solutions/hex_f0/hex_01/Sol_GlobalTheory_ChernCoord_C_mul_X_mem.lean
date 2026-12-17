-- Prove2me | solution 1 for GlobalTheory.ChernCoord.C_mul_X_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:35:34.503751+00:00
-- url     : https://prove2.me/submissions/886b869a-5202-451e-9b1a-129a503751ea

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ChernCoord
namespace GlobalTheory.ChernCoord
theorem _root_.solution {σ : Type} {a : MvPolynomial σ ℂ} (ha : a.IsHomogeneous 1) :
    Polynomial.C a * Polynomial.X ∈ gradedSubring σ := by
  intro k
  rw [Polynomial.coeff_C_mul_X]
  split_ifs with h
  · subst h; exact ha
  · exact isHomogeneous_zero _ _ _
end GlobalTheory.ChernCoord
