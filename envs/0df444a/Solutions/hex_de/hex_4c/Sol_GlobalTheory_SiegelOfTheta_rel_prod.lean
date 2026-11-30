-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.rel_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:15:43.696162+00:00
-- url     : https://prove2.me/submissions/fe1ef73c-191d-494f-8066-f8ecd1d52384

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
variable {G U : Type} [CommGroup G] [CommGroup U]
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution (R : G → U → Prop) (h₁ : R 1 1) (hm : ∀ x x' c c', R x c → R x' c' → R (x * x') (c * c'))
    {k : ℕ} (hk : 1 ≤ k) {z : U} (hz : z ^ k = 1) {I : Type} [Fintype I] (p : I → G) (hp : ∀ i, p i ^ k = 1)
    (m : I → ℤ) (h : ∀ i, R (p i) (z ^ m i)) (a : I → ℤ) : R (∏ i, p i ^ a i) (z ^ ∑ i, a i * m i) := by
  let M : Submonoid (G × U) :=
    { carrier := {q | R q.1 q.2}, one_mem' := h₁, mul_mem' := fun {q q'} H H' => hm _ _ _ _ H H' }
  have key : ∀ i, ((p i, z ^ m i) : G × U) ^ a i ∈ M := fun i => by
    have f : IsOfFinOrder ((p i, z ^ m i) : G × U) := isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Prod.ext (hp i) (by
      show (z ^ m i) ^ k = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow])⟩
    exact (Submonoid.powers_le.2 (show ((p i, z ^ m i) : G × U) ∈ M from h i))
      (f.mem_powers_iff_mem_zpowers.2 (Subgroup.zpow_mem_zpowers _ _))
  have := M.prod_mem (t := Finset.univ) fun i _ => key i
  have e : ∏ i, ((p i, z ^ m i) : G × U) ^ a i = (∏ i, p i ^ a i, z ^ ∑ i, a i * m i) := by
    refine Prod.ext (by simp [Prod.fst_prod]) ?_
    have s := map_prod (zpowersHom U z) (fun i => Multiplicative.ofAdd (a i * m i)) Finset.univ
    rw [← ofAdd_sum] at s
    refine Eq.trans ?_ s.symm
    simp [Prod.snd_prod, ← zpow_mul, mul_comm]
  rw [e] at this
  exact this
end GlobalTheory.SiegelOfTheta
