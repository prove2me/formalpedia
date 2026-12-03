-- Prove2me | solution 1 for GlobalTheory.BranchPurity.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:05.492943+00:00
-- url     : https://prove2.me/submissions/cc6be246-42de-4190-8f5a-069eb09b53ca

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS
import Definitions.hex_cf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeOfHeightOne
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePuncturedStatement
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFractionFieldOfEtaleHeightOne
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_ef.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleHeightOneOfRegularLocalRing
import Theorems.hex_60.hex_a4.Thm_GlobalTheory_BranchPurity_dim_lt
import Theorems.hex_3a.hex_71.Thm_GlobalTheory_BranchPurity_regular_localization
import Theorems.hex_30.hex_d8.Thm_GlobalTheory_BranchPurity_integrallyClosed
import Theorems.hex_34.hex_61.Thm_GlobalTheory_BranchPurity_not_isField_localization
import Theorems.hex_2e.hex_ae.Thm_GlobalTheory_PurFree_free_of_isIntegrallyClosed
import Theorems.hex_b7.hex_90.Thm_GlobalTheory_PurityDisc_etale_of_etale_height_one
import Theorems.hex_c1.hex_38.Thm_GlobalTheory_T_free_of_etale_on_punctured_spectrum
import Theorems.hex_20.hex_e2.Thm_GlobalTheory_atPrime_tensor_isDomain_isIntegrallyClosed_faithfulSMul
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_etale_fractionField_of_etale_height_one
import Theorems.hex_83.hex_f1.Thm_GlobalTheory_etale_localization_atPrime_of_height_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.BranchPurity
namespace GlobalTheory.BranchPurity
theorem _root_.solution : ∀ (n : ℕ) (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [Module.Finite R A] [FaithfulSMul R A], (maximalIdeal R).spanFinrank = n → (((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) → ¬ IsField R → (∀ (p : Ideal R) [p.IsPrime], p.height = 1 → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → Algebra.Etale R A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro R A _ _ _ _ _ _ _ _ _ _ hn hR hF hA
  haveI : IsIntegrallyClosed R := integrallyClosed R hR
  have hfree : Module.Free R A := by
    by_cases h2 : ringKrullDim R ≤ 2
    · exact GlobalTheory.PurFree.free_of_isIntegrallyClosed R A hR h2
    · refine GlobalTheory.T.free_of_etale_on_punctured_spectrum R A hR ?_ ?_
      · rw [not_le] at h2
        have h2' : ((2 : ℕ) : WithBot ℕ∞) < ringKrullDim R := by exact_mod_cast h2
        rw [← hR] at h2' ⊢
        have : 2 < (maximalIdeal R).spanFinrank := by exact_mod_cast h2'
        exact_mod_cast this
      · intro p _ hp
        by_cases hb : p = ⊥
        · subst hb
          exact GlobalTheory.etale_fractionField_of_etale_height_one R A hF hA
        obtain ⟨hdom, hic, hfs⟩ := GlobalTheory.atPrime_tensor_isDomain_isIntegrallyClosed_faithfulSMul R A p
        have hlt := dim_lt R p hp
        have hreg := regular_localization R hR p
        refine IH (maximalIdeal (Localization.AtPrime p)).spanFinrank ?_ (Localization.AtPrime p)
          (TensorProduct R (Localization.AtPrime p) A) rfl hreg (not_isField_localization R p hb)
          (GlobalTheory.etale_localization_atPrime_of_height_one R A p hA)
        rw [← hreg, ← hR, hn] at hlt
        exact_mod_cast hlt
  exact GlobalTheory.PurityDisc.etale_of_etale_height_one R A hF hA
end GlobalTheory.BranchPurity
