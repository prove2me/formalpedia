-- Prove2me | solution 1 for GlobalTheory.fontaine_litFont_assembled
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:38.341474+00:00
-- url     : https://prove2.me/submissions/8c0cc235-b54a-4a96-a5bf-671b8d7282fd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_5f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleFunctorExactOnLatticesStatement
import Definitions.hex_7d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithfulStatement
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_7d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiOperatorEtalePhiGammaModuleStatement
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGoodStatement
import Definitions.hex_a6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsi
import Theorems.hex_35.hex_5b.Thm_GlobalTheory_T_etaleFunctor_exact_on_lattices
import Theorems.hex_19.hex_5e.Thm_GlobalTheory_T_etaleRing_free_over_frobenius_image
import Theorems.hex_c9.hex_2f.Thm_GlobalTheory_T_exists_psi_operator_etale_phiGamma_module
import Theorems.hex_c4.hex_ab.Thm_GlobalTheory_T_wachFunctorRing_psiOperator_exists_of_good
import Theorems.hex_29.hex_20.Thm_GlobalTheory_T_wachFunctor_fullyFaithful
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
theorem solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.InvariantsGenerators.LitFont D HW F := by
  intro D HW F
  unfold Formalism.MainNotions.InvariantsGenerators.LitFont
  intro l _ K LL hA
  unfold Formalism.MainNotions.InvariantsGenerators.FontCore
  have hff := GlobalTheory.T.wachFunctor_fullyFaithful D HW F l K 1 LL hA.2.2
  have hex := GlobalTheory.T.etaleFunctor_exact_on_lattices D HW F l K 1 LL hA.2.2
  have hpd := GlobalTheory.T.exists_psi_operator_etale_phiGamma_module D HW F l K 1 LL hA.2.2
  have hpe := GlobalTheory.T.wachFunctorRing_psiOperator_exists_of_good D HW F l K 1 LL hA.2.2
  have hfr := GlobalTheory.T.etaleRing_free_over_frobenius_image D HW F l K 1 LL hA.2.2
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  refine ⟨hff, hex, ?_, hpd⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hpe
  refine ⟨ψ, h1, h2, ?_, ?_⟩
  · rw [hp]; exact h3
  · intro x
    obtain ⟨c, hc, -⟩ := hfr x
    rw [hp]
    exact ⟨c, hc⟩
