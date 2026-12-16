-- Prove2me | solution 1 for GlobalTheory.ShFam.PerDet.perFr_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:37:07.312413+00:00
-- url     : https://prove2.me/submissions/0d875de6-7da8-4cac-8043-c214cc07fe6d

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.ShFam.PerDet
theorem _root_.solution {r : ℕ} (X : Data E r) (y : Frame X.Ψ r) (v : Fin r → E) (T : E →+* ℂ) (hT : T ∈ X.Ψ)
    (i : ℕ) (hi : X.p0 + i < r) :
    Formalism.L2.PjFree.perFr X y v T i = ((mat y ⟨T, hT⟩)⁻¹.mulVec (Data.emb T v)) ⟨X.p0 + i, hi⟩ := by
  rw [Formalism.L2.PjFree.perFr, dif_pos hT, dif_pos hi]
end GlobalTheory.ShFam.PerDet
