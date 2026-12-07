-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.rootsField_le_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:56:28.852092+00:00
-- url     : https://prove2.me/submissions/5eebf305-3967-4134-8c19-07581dd96997

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_62.hex_42.Thm_GlobalTheory_Mem_FieldsEx_dvd_card_GL
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {P : Pre} (D : FieldDat P) (C : Chars P)
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution : rootsField P ≤ D.Om := by
  have hr : 2 ≤ P.R.r := by
    have := P.R.two_le_m
    have := P.R.m_add_three_le_k
    unfold Ranks.r
    omega
  have hf : P.R.f ≠ 0 := mul_ne_zero two_ne_zero P.R.ord_pos.ne'
  have hg : ∀ k, P.host.g k * (P.host.g k - 1) ∣ P.restRowsFiniteGroupCard := fun k =>
    ((dvd_card_GL (P.host.g_prime k) hr).trans (dvd_pow_self _ hf)).trans
      (Finset.dvd_prod_of_mem (fun k : Fin 2 => Nat.card (GL (Fin P.R.r) (ZMod (P.host.g k))) ^ P.R.f)
        (Finset.mem_univ k))
  have key : ∀ {N}, N ∣ rootOrder P → cycField N ≤ D.Om := fun h =>
    (cycField_mono (rootOrder_ne_zero P) h).trans D.cycField_le_Om
  have h1 : P.restRowsFiniteGroupCard ∣ rootOrder P := Nat.dvd_lcm_left _ _
  have h2 : 3 ^ 4 * 5 ^ 4 ∣ rootOrder P := Nat.dvd_lcm_right _ _
  exact sup_le (sup_le (sup_le (sup_le (key h1) (key ((hg 0).trans h1))) (key ((hg 1).trans h1)))
    (key ((dvd_mul_right _ _).trans h2))) (key ((dvd_mul_left _ _).trans h2))
end GlobalTheory.Mem.FieldsEx
