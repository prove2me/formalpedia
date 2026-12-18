-- Prove2me | solution 1 for GlobalTheory.FracDescend.bcTate_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:15.045881+00:00
-- url     : https://prove2.me/submissions/35678f28-6995-47fe-a3fb-3e32c3ffa1f5

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleExtensionOfGeneric
import Theorems.hex_77.hex_00.Thm_GlobalTheory_FracDescend_bcTate_conv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FracDescend
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.FracDescend
theorem _root_.solution (G : PDivGroup p R) (x y : G.Tate) :
    bcTate K (x + y) = bcTate K x + bcTate K y :=
  TateOver.ext_conv fun n => (toBaseChange_pts_bijective (R := R) K (A := G.A n) K fun _ => rfl).1 (by
    rw [TateOver.add_conv, map_mul, bcTate_conv, bcTate_conv, bcTate_conv, TateOver.add_conv, map_mul])
end GlobalTheory.FracDescend
