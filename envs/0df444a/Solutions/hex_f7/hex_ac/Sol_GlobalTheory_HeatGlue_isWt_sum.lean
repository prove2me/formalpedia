-- Prove2me | solution 1 for GlobalTheory.HeatGlue.isWt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:02:38.846873+00:00
-- url     : https://prove2.me/submissions/45814743-e016-464b-bd8d-ed56deb0cbb0

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldConstFnEqZeroStatement
import Definitions.hex_e9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPreservesRaynaudTorusWeightStatement
import Definitions.hex_db.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusWeightScalarZeroCharacterEqOneStatement
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Theorems.hex_09.hex_48.Thm_GlobalTheory_HeatGlue_isWt_add
import Theorems.hex_a6.hex_99.Thm_GlobalTheory_HeatGlue_isWt_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_UU_isWt_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatGlue
open GlobalTheory.KS
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa)
variable {Y}
namespace GlobalTheory.HeatGlue
theorem _root_.solution {α : Q.X} {W : Y.H.left.Opens} {β : Type} (s : Finset β) (f : β → Γ(Y.H.left, W))
    (hf : ∀ b ∈ s, IsWt Y α W (f b)) : IsWt Y α W (∑ b ∈ s, f b) :=
  Finset.sum_induction f (IsWt Y α W) (fun _ _ => isWt_add) (isWt_zero α W) hf
end GlobalTheory.HeatGlue
