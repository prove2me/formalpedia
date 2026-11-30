-- Prove2me | Theorems.hex_0e.hex_7d.Thm_GlobalTheory_FrameGen_exists_gen_chart
-- name    : GlobalTheory.FrameGen.exists_gen_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:00:25.443086+00:00
-- url     : https://prove2.me/theorems/0e7dc88c-8806-4402-8c97-28cc8584e39d
-- title:
--   Frame Gen: exists gen chart
-- statement:
--   The Frame Gen construction uses the exists gen chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L289-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L289-L304

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}

theorem GlobalTheory.FrameGen.exists_gen_chart {A : LB Z} (hA : A.IsLB) {Y : Scheme.{0}} (y : Y ⟶ Z) (i : A.ι) (hy : ∀ t, y t ∈ A.U i)
    (u : Γ(Y, ⊤)ˣ) : ∃ e : LB.Gen (A.pull y), e.IsGen ∧ ∀ (Y' : Scheme.{0}) (r : Y' ⟶ Y) (z : Y') (J), Good A z J →
      val (L := A) (φ := fun _ : PUnit => y) (ε := fun _ => 1) e r z J =
        gm (r ≫ y) z _ (A.g (J (r ≫ y)) i) * gm r z ⊤ u := by sorry
