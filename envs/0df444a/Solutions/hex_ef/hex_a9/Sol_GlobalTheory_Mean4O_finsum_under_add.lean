-- Prove2me | solution 1 for GlobalTheory.Mean4O.finsum_under_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:11.92347+00:00
-- url     : https://prove2.me/submissions/c90c67b5-8e3d-43e1-ab02-160e21d2f228

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Theorems.hex_46.hex_37.Thm_GlobalTheory_Mean4O_finite_pts_under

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.Mean4O
theorem _root_.solution (σ : F →+* ℂ) {x : Y.X} (hx : IsClosed ({x} : Set Y.X)) (f g : Pts Y σ → ℝ) :
    ∑ᶠ (z : Pts Y σ) (_ : under z = x), (f z + g z) =
      (∑ᶠ (z : Pts Y σ) (_ : under z = x), f z) + ∑ᶠ (z : Pts Y σ) (_ : under z = x), g z := by
  have := finite_pts_under (Y := Y) σ hx
  letI := Fintype.ofFinite {z : Pts Y σ // under z = x}
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
end GlobalTheory.Mean4O
