-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZDerivJac.exists_jac_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:03:28.550555+00:00
-- url     : https://prove2.me/submissions/5e14835e-a3cb-4c8d-a7b4-4ee135688f87

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_b1.hex_36.Thm_GlobalTheory_CompanionTheory_BZDerivJac_exists_proj
import Theorems.hex_6c.hex_9c.Thm_GlobalTheory_CompanionTheory_BZDerivJac_embM_eq_leviEmb
import Theorems.hex_53.hex_87.Thm_GlobalTheory_CompanionTheory_BZDerivJac_unipRad_le_derUnip
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_CompanionTheory_BZDerivJac_derChar_eq_one
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_T_restriction_mirabolic_twisted_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZDerivJac
theorem _root_.solution (ψ : AddChar k Circle) (n j : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V) :
    ∃ L : Jacquet π (unipRad k (stdBlocks (dd n (j + 1)) (dd_sum n j))) →ₗ[ℂ]
        TwJacquet (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1,
      Function.Surjective L ∧ ∀ (g : GL (Fin n) k) (v : V),
        L (Submodule.Quotient.mk (π (leviEmb k (stdBlocks (dd n (j + 1)) (dd_sum n j))
          (Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g)) v)) =
        GlobalTheory.BZMir.deriv k ψ j π g (L (Submodule.Quotient.mk v)) := by
  obtain ⟨p, hp, hq, hk⟩ := exists_proj ψ n j (resM k π)
  let q : V →ₗ[ℂ] TwJacquet (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1 :=
    (twKer (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1).mkQ ∘ₗ p
  have hker : twKer π (unipRad k (stdBlocks (dd n (j + 1)) (dd_sum n j))) 1 ≤ LinearMap.ker q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, rfl⟩
    have hmem : (u : GL (Fin (n + j + 1)) k) ∈ derUnip k (n + j + 1) n := unipRad_le_derUnip _ u.2
    have h1 : π (u : GL (Fin (n + j + 1)) k) v - (((1 : (unipRad k (stdBlocks (dd n (j + 1)) (dd_sum n j))) →* ℂˣ) u : ℂˣ) : ℂ) • v ∈
        twKer π (derUnip k (n + j + 1) n) (derChar k ψ (n + j + 1) n) :=
      Submodule.subset_span ⟨⟨u, hmem⟩, v, by rw [derChar_eq_one (dd_sum n j) ψ ⟨u, hmem⟩ u.2]; rfl⟩
    rw [← GlobalTheory.T.restriction_mirabolic_twisted_kernel k ψ (n + j) n V π] at h1
    exact (Submodule.Quotient.mk_eq_zero _).2 (hk (Submodule.mem_map_of_mem h1))
  refine ⟨(twKer π (unipRad k (stdBlocks (dd n (j + 1)) (dd_sum n j))) 1).liftQ q hker, ?_, fun g v => ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := hp y
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  · rw [← embM_eq_leviEmb]
    exact congrArg (twKer (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1).mkQ (hq (levi k n g) v)
end GlobalTheory.CompanionTheory.BZDerivJac
