-- Prove2me | solution 1 for GlobalTheory.BoxQk.exists_isBoxQk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:42.184285+00:00
-- url     : https://prove2.me/submissions/1e3d1571-4d04-450e-9cc0-25ce8409ee38

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_BoxQk_exists_boxGt
import Theorems.hex_f1.hex_11.Thm_GlobalTheory_BoxQk_box_isZero
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_BoxQk_box_isAdd
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_BoxQk_box_isIota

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
namespace GlobalTheory.BoxQk
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R)
    (pD : IsPowDeg D' D j) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) (p : Fin j → QkPt D F k),
    ∃ p' : QkPt D' F k, IsBoxQk pD F k p' p := by
  intro hG R _ _ j D D' pD F _ _ k p
  choose box hbox using fun g : Fin j → GtPtF D F => exists_boxGt pD hG g
  choose h hn hι using fun i => (p i).eq
  choose gs g₀ gst gl using hn
  have hy : pD.xe (pD.xe.symm fun i => (p i).y) = fun i => (p i).y := pD.xe.apply_symm_apply _
  refine ⟨⟨pD.xe.symm fun i => (p i).y, box fun i => (p i).g, box h,
    ⟨fun n => box fun i => gs i n, box_isZero pD (hbox _) g₀,
      fun n => box_isAdd pD hG (hbox _) (hbox _) (hbox _) fun i => gst i n, congrArg box (funext gl)⟩,
    box_isIota pD (hbox _) _ fun i => ?_⟩, hy, hbox _⟩
  rw [hy]
  exact hι i
end GlobalTheory.BoxQk
