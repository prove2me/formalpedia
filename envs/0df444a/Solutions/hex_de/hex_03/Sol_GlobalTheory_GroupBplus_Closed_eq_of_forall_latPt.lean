-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Closed.eq_of_forall_latPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:47:24.581994+00:00
-- url     : https://prove2.me/submissions/26d7c236-93f6-485f-a741-fe65b2eeccba

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_d3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairings
import Theorems.hex_c6.hex_7c.Thm_GlobalTheory_GroupBplus_Closed_latPt_surjective_base
import Theorems.hex_0d.hex_1a.Thm_GlobalTheory_TateFree_eq_of_forall_pts
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k]
  {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k}
namespace GlobalTheory.GroupBplus.Closed
theorem _root_.solution [IsAlgClosed k] [CharZero k] (tw : GG.TorsionTower t.G) (I : GeomTate Dw t) (n : ℕ)
    {a b : GG.A n} (h : ∀ x, latPt tw I n x a = latPt tw I n x b) : a = b :=
  TateFree.eq_of_forall_pts k k (GG.A n) fun z => by
    obtain ⟨x, rfl⟩ := latPt_surjective_base tw I n z
    exact h x
end GlobalTheory.GroupBplus.Closed
