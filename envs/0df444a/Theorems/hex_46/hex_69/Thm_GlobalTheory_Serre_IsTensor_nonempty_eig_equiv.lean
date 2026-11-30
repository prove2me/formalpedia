-- Prove2me | Theorems.hex_46.hex_69.Thm_GlobalTheory_Serre_IsTensor_nonempty_eig_equiv
-- name    : GlobalTheory.Serre.IsTensor.nonempty_eig_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:39.534814+00:00
-- url     : https://prove2.me/theorems/46699917-b410-5c97-b3f8-10517e5e49bd
-- title:
--   Is Tensor: nonempty eig equiv
-- statement:
--   The Is Tensor construction uses the nonempty eig equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/HomLieEquivScalarTmul.lean#L381-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/HomLieEquivScalarTmul.lean#L381-L397

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {R : Type} [CommRing R] {O O' : Type} [CommRing O] [CommRing O']
  {G H : Over (Sp R)} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H]
open GlobalTheory.Serre.IsTensor
variable {a : OAct O G} {b : OAct O H} {M : Type} [AddCommGroup M] [Module O M]
  (h : IsTensor H b G a M) [Algebra O R]
variable [Algebra O O'] [Module O' M] [IsScalarTower O O' M]

theorem GlobalTheory.Serre.IsTensor.nonempty_eig_equiv [Algebra O' R] [IsScalarTower O O' R] [Module.Finite O M]
    [Module.Projective O M] [Algebra.FormallyUnramified R (R ⊗[O] O')]
    [Algebra.EssFiniteType R (R ⊗[O] O')] {N : Type} [AddCommGroup N] [Module R N] [Module O N]
    [Module O' N] [IsScalarTower O R N] [IsScalarTower O' R N] [IsScalarTower O O' N]
    (e : N ≃ₗ[R] Lie.eig a (algebraMap O R)) :
    Nonempty (N ⊗[O'] M ≃ₗ[R] Lie.eig (h.algAct O') (algebraMap O' R)) := by sorry
