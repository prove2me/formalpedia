-- Prove2me | solution 1 for GlobalTheory.KernelYoneda.nonempty_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:37.311539+00:00
-- url     : https://prove2.me/submissions/4573a5f9-9f78-41b4-ab17-f2ebcfbc765d

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_10.hex_e6.Thm_GlobalTheory_KernelYoneda_exists_hom_of_rel
import Theorems.hex_ab.hex_9e.Thm_GlobalTheory_KernelYoneda_comp_eq_id
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KernelYoneda
open Matrix
variable {A : Type} [CommRing A]
open TrivSqZeroExt
namespace GlobalTheory.KernelYoneda
theorem _root_.solution {a b a' b' : ℕ} (D : Matrix (Fin b) (Fin a) A) (D' : Matrix (Fin b') (Fin a') A)
    (Rel : ∀ (R : Type) [CommRing R] (_ : A →+* R), (Fin a → R) → (Fin a' → R) → Prop)
    (zero : Rel A (RingHom.id A) 0 0)
    (nat : ∀ (R S : Type) [CommRing R] [CommRing S] (g : A →+* R) (h : R →+* S) v w,
      Rel R g v w → Rel S (h.comp g) (h ∘ v) (h ∘ w))
    (ex : ∀ (R : Type) [CommRing R] (g : A →+* R) v, (D.map g).mulVec v = 0 →
      ∃ w, (D'.map g).mulVec w = 0 ∧ Rel R g v w)
    (un : ∀ (R : Type) [CommRing R] (g : A →+* R) v w w', (D'.map g).mulVec w = 0 →
      (D'.map g).mulVec w' = 0 → Rel R g v w → Rel R g v w' → w = w')
    (ex' : ∀ (R : Type) [CommRing R] (g : A →+* R) w, (D'.map g).mulVec w = 0 →
      ∃ v, (D.map g).mulVec v = 0 ∧ Rel R g v w)
    (un' : ∀ (R : Type) [CommRing R] (g : A →+* R) v v' w, (D.map g).mulVec v = 0 →
      (D.map g).mulVec v' = 0 → Rel R g v w → Rel R g v' w → v = v') :
    Nonempty (Coker D' ≃ₗ[A] Coker D) := by
  obtain ⟨α, hα⟩ := exists_hom_of_rel D D' Rel zero nat ex un
  obtain ⟨β, hβ⟩ := exists_hom_of_rel D' D (fun R _ g w v => Rel R g v w) zero
    (fun R S _ _ g h w v => nat R S g h v w) ex' (fun R _ g w v v' => un' R g v v' w)
  exact ⟨LinearEquiv.ofLinear α β (comp_eq_id D D' Rel nat un' α β hα hβ)
    (comp_eq_id D' D (fun R _ g w v => Rel R g v w) (fun R S _ _ g h w v => nat R S g h v w)
      (fun R _ g w w' v => un R g v w w') β α hβ hα)⟩
end GlobalTheory.KernelYoneda
