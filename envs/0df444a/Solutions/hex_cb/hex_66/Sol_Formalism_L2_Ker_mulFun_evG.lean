-- Prove2me | solution 1 for Formalism.L2.Ker.mulFun_evG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:18.368388+00:00
-- url     : https://prove2.me/submissions/2b528170-9158-4c26-b226-271b449d3e0d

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
import Theorems.hex_55.hex_3d.Thm_Formalism_L2_Ker_eval_frDet
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open MvPolynomial Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {a b : ℕ} {Y Y' : Type}
namespace Formalism.L2.Ker
theorem _root_.solution {K : Type} [Field K] {fr : Y → ι → Matrix (Fin a) (Fin a) ℂ} (hdet : ∀ y τ, (fr y τ).det ≠ 0) (σ : K →+* ℂ) (sh sS : ι → ℤ) (n : ι → ℕ)
    (hn : ∀ τ, sh τ + sS τ = n τ) (P : Pol K ι a) :
    mulFun (fun y => ∏ τ, (fr y τ).det ^ sS τ) (evG fr sh σ P) = frPolyG fr (map σ P * ∏ τ, frDet ℂ a τ ^ n τ) := by
  funext y
  show (∏ τ, (fr y τ).det ^ sS τ) * ((∏ τ, (fr y τ).det ^ sh τ) * eval₂ σ (fun k : ι × Fin a × Fin a => fr y k.1 k.2.1 k.2.2) P) =
    eval (fun k : ι × Fin a × Fin a => fr y k.1 k.2.1 k.2.2) (map σ P * ∏ τ, frDet ℂ a τ ^ n τ)
  rw [map_mul, eval_map, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_pow, eval_frDet, ← zpow_add₀ (hdet y τ), add_comm, hn, zpow_natCast]
  rfl
end Formalism.L2.Ker
