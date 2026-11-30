-- Prove2me | Theorems.hex_07.hex_88.Thm_GlobalTheory_box_id_rig
-- name    : GlobalTheory.box_id_rig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:15:48.119287+00:00
-- url     : https://prove2.me/theorems/07881229-d54b-5e10-8ad2-96705eb88152
-- title:
--   Global Theory: box id rig
-- statement:
--   The Global Theory construction uses the box id rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/WchartCompLePull.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/WchartCompLePull.lean#L46-L71

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_a0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WchartCompLePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.box_id_rig : ∀ (S : Scheme.{0}) (G' G : Over S) [GrpObj G'] [IsCommMonObj G'] [GrpObj G] [IsCommMonObj G] (j : ℕ) (p : IsPowGrp G' G j) (L : LB G.left), L.IsLB → ∀ r : LB.Gen (L.pull (eSec G)), r.IsGen → ∃ w : LB.Iso (boxLB L p.pr) (boxLB L p.pr), w.IsGen ∧ (∃ b : LB.Gen (LB.LinComb L (K := Fin j) (fun i => eSec G' ≫ (p.pr i).left) (fun _ => 1)), GeneratorPullback.MapsAt L (boxLB L p.pr) (fun i => (p.pr i).left) w (eSec G') 1 (boxRig p L r) b ∧ LB.Gen.Corr L _ _ _ _ b (GeneratorPullback.finProdGen L (J := Fin j) (fun _ _ => eSec G) (fun _ _ => 1) (fun _ => r))) ∧ ∀ (K : Type) [Fintype K] (Y : Scheme.{0}) (φ : K → (Y ⟶ G'.left)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb (boxLB L p.pr) φ ε)), t.IsGen → LB.Gen.Maps (LB.linCombIso w φ ε) t t := by sorry
