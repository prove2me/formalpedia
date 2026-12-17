-- Prove2me | solution 1 for GlobalTheory.FlagBundle.FrameChange.par_of_top_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:42:20.288821+00:00
-- url     : https://prove2.me/submissions/0d377e5e-508c-4206-81f5-fd4e59a0b188

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.FrameChange
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
namespace GlobalTheory.FlagBundle.FrameChange
theorem _root_.solution {O : Subring K} {g : GlobalTheory.FlagBundle.Mat m K}
    (h1 : GlobalTheory.FlagBundle.Par k ⊤ g) (h2 : GlobalTheory.FlagBundle.Par 0 O g) : GlobalTheory.FlagBundle.Par k O g := fun τ =>
  ⟨(h2 τ).1, (h2 τ).2.1, (h2 τ).2.2.1, (h1 τ).2.2.2⟩
end GlobalTheory.FlagBundle.FrameChange
