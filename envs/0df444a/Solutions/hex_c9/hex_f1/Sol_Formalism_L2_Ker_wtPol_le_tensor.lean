-- Prove2me | solution 1 for Formalism.L2.Ker.wtPol_le_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:55:19.641491+00:00
-- url     : https://prove2.me/submissions/c86eedf8-d761-4c8d-90fa-3f9c01873292

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_fd.hex_ba.Thm_Formalism_L2_Ker_coeff_psi_mem
import Theorems.hex_6d.hex_13.Thm_Formalism_L2_Ker_atPos_fixed
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_Ker_atPos_prod
import Theorems.hex_22.hex_a1.Thm_Formalism_L2_Ker_mem_TS_empty
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
namespace Formalism.L2.Ker
theorem _root_.solution [Fintype ι] [Infinite K] (ν : ι → Fin n → ℕ) :
    WtPol K ν ≤ tensorLat K K fun τ => dualWeyl K n n (ν τ) := by
  classical
  intro Q hQ
  have key : ∀ S : Finset ι, Q ∈ TS (fun τ => dualWeyl K n n (ν τ)) S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact mem_TS_empty _ Q
    | insert τ S _ ih =>
      obtain ⟨T, hT⟩ := Submodule.exists_isCompl (dualWeyl K n n (ν τ))
      set π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
        (dualWeyl K n n (ν τ)).subtype ∘ₗ Submodule.projectionOnto _ T hT with hπ
      have hfix : atPos τ π Q = Q := by
        refine atPos_fixed τ π Q fun r => ?_
        have h := Submodule.projectionOnto_apply_left hT (⟨coeff r (psi τ Q), coeff_psi_mem hQ τ r⟩ : dualWeyl K n n (ν τ))
        have h' : Submodule.projectionOnto _ T hT (coeff r (psi τ Q)) = ⟨coeff r (psi τ Q), coeff_psi_mem hQ τ r⟩ := h
        rw [hπ, LinearMap.comp_apply, h']
        rfl
      have hle : TS (fun τ => dualWeyl K n n (ν τ)) S ≤ (TS (fun τ => dualWeyl K n n (ν τ)) (insert τ S)).comap (atPos τ π) := by
        unfold TS
        rw [Submodule.span_le]
        rintro P ⟨F, hF, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, atPos_prod]
        refine Submodule.subset_span ⟨_, fun σ hσ => ?_, rfl⟩
        by_cases h : σ = τ
        · subst h
          rw [Function.update_self]
          exact (Submodule.projectionOnto _ T hT (F σ)).2
        · rw [Function.update_of_ne h]
          exact hF σ ((Finset.mem_insert.1 hσ).resolve_left h)
      have := hle ih
      rw [Submodule.mem_comap, hfix] at this
      exact this
  have h := key Finset.univ
  unfold TS at h
  unfold tensorLat
  refine Submodule.span_mono ?_ h
  rintro P ⟨F, hF, rfl⟩
  exact ⟨F, fun s => hF s (Finset.mem_univ s), rfl⟩
end Formalism.L2.Ker
