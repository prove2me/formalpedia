-- Prove2me | Theorems.hex_29.hex_20.Thm_GlobalTheory_TauLocal_exists_tau_local
-- name    : GlobalTheory.TauLocal.exists_tau_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T05:07:40.491105+00:00
-- url     : https://prove2.me/theorems/2920ec2b-96e7-5d32-aefd-47ec58f9e988
-- title:
--   Tau Local: exists tau local
-- statement:
--   The Tau Local construction uses the exists tau local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L265-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L265-L327

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {R : Type} [CommRing R] [IsLocalRing R] {B : Over (Sp R)} [GrpObj B] [IsCommMonObj B]

theorem GlobalTheory.TauLocal.exists_tau_local (M : RigLB B) (cub : CubicalStr B M) {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    (c : X → (𝟙_ (Over (Sp R)) ⟶ B)) (c_add : ∀ a b, c (a + b) = c a * c b) :
    ∃ tau : ∀ a b : X, LB.Gen (LB.LinComb M.L (PolDeg.lamPts (c a) (c b)) PolDeg.negε),
      (∀ a b, (tau a b).IsGen) ∧
      (∀ a b z J, Good M.L z J → val (tau a b) (𝟙 _) z J = val (tau b a) (𝟙 _) z J) ∧
      (∀ a a' b z J, Good M.L z J →
        val (tau (a + a') b) (𝟙 _) z J * cubV cub z J (c a) (c a') (c b) =
          val (tau a b) (𝟙 _) z J * val (tau a' b) (𝟙 _) z J) := by sorry
