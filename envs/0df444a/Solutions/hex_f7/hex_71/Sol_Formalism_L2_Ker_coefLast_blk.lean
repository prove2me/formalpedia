-- Prove2me | solution 1 for Formalism.L2.Ker.coefLast_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:10.071157+00:00
-- url     : https://prove2.me/submissions/136d1f12-75cf-4f91-b8f0-c4156168d689

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_bb.hex_59.Thm_Formalism_L2_Ker_coefLast_monomial
import Theorems.hex_7f.hex_2a.Thm_Formalism_L2_Ker_weight_top
import Theorems.hex_cd.hex_c3.Thm_Formalism_L2_Col_Br_coefLast_monomial
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open Classical
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
namespace Formalism.L2.Ker
theorem _root_.solution {N n : ℕ} (hN : N = n + 1) (b : ι → Fin n → ℕ) (τ0 : ι) {f : Pol K ι N} {D d : ℕ}
    (hf : IsWeightedHomogeneous (weylTwoBlockMatrix τ0 N) f D) (hD : D = d + ∑ s, b τ0 s) :
    IsWeightedHomogeneous (weylTwoBlockMatrix τ0 n) (coefLast hN b f) d := by
  rw [← mem_weightedHomogeneousSubmodule, f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [show monomial m (coeff m f) = coeff m f • monomial m (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coefLast_monomial]
  refine Submodule.smul_mem _ _ ?_
  split_ifs with ht
  · rw [mem_weightedHomogeneousSubmodule]
    apply isWeightedHomogeneous_monomial
    have h1 := hf (mem_support_iff.mp hm)
    rw [weight_top hN b τ0 m ht, hD] at h1
    omega
  · exact Submodule.zero_mem _
end Formalism.L2.Ker
