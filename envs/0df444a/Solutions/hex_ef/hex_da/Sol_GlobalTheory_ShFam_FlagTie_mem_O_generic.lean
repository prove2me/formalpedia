-- Prove2me | solution 1 for GlobalTheory.ShFam.FlagTie.mem_O_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:07:23.67218+00:00
-- url     : https://prove2.me/submissions/7ddd9d91-4ff5-4e3a-b5c1-c65a1afa757c

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullFlagFamilyLieCompatibleGraded
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_FlagBundle_mem_O_ratOf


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
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagTie
variable {F : Type} [Field F] {ι : Type} [Finite ι] {m : ι → ℕ}
namespace GlobalTheory.ShFam.FlagTie
theorem _root_.solution (Y : Var F) (x : Y.Fn) : x ∈ ((ratOf Y).O (genericPoint Y.X)).toSubring :=
  (mem_O_ratOf (Y := Y) (y := genericPoint Y.X) (g := x)).2 ⟨x, by
    show (Y.X.presheaf.stalkSpecializes _).hom x = x
    rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl⟩
end GlobalTheory.ShFam.FlagTie
