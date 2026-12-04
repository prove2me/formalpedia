-- Prove2me | solution 1 for GlobalTheory.HTLat.weil_perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:55:28.907607+00:00
-- url     : https://prove2.me/submissions/e75f633d-ee33-4221-ac55-b8c4e086c47a

import Mathlib
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerIdealCompOfSurjective
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_77.hex_67.Thm_GlobalTheory_ChTor_exists_weil_function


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C))
variable {A} {k : ℕ}
namespace GlobalTheory.HTLat
theorem _root_.solution (hk : 1 ≤ k) (κ : Pts A.A → Cˣ)
    (hκ : ∀ z z', z ^ k = 1 → z' ^ k = 1 → κ (z * z') = κ z * κ z') :
    ∃! s : Pts A.A, s ^ k = 1 ∧ ∀ z, z ^ k = 1 → weil A k z s = κ z := ((exists_weil_function C A).choose_spec k hk).2.2.2 κ hκ
end GlobalTheory.HTLat
