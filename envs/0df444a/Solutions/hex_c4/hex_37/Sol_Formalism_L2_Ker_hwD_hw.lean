-- Prove2me | solution 1 for Formalism.L2.Ker.hwD_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:32:36.932282+00:00
-- url     : https://prove2.me/submissions/f2fdd1cc-75aa-4709-96cc-3f9bef6f6c79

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
import Theorems.hex_72.hex_25.Thm_Formalism_L2_Ker_fockB_comm
import Theorems.hex_76.hex_aa.Thm_Formalism_L2_Ker_lb_fockB_zero_right
import Theorems.hex_31.hex_00.Thm_Formalism_L2_Ker_lb_fockB_smul_right
import Theorems.hex_43.hex_f1.Thm_Formalism_L2_Ker_lb_fockB_sub_left
import Theorems.hex_4c.hex_4f.Thm_Formalism_L2_Ker_hwD_fockB_rE
import Theorems.hex_86.hex_ef.Thm_Formalism_L2_Ker_hwD_rE_mem
import Theorems.hex_61.hex_f9.Thm_Formalism_L2_Ker_hwD_sep
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key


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
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] [CharZero K] {N : ℕ}
variable {n : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) (p v : MvPolynomial (Fin N × Fin N) K)
    (hp : IsHwRow hN sg p) (hv : v ∈ nablaSq K N lam) (h : ∀ f ∈ nablaSq K N lam, fockB f v = fockB f p) :
    IsHwRow hN sg v := by
  have hmem : ∀ (a a' : Fin N) (f : MvPolynomial (Fin N × Fin N) K), f ∈ nablaSq K N lam →
      rE K N N a a' f ∈ nablaSq K N lam := fun a a' f hf => hwD_rE_mem (ν := lam.natW) hf a a'
  have key : ∀ (a a' : Fin N) (f : MvPolynomial (Fin N × Fin N) K), f ∈ nablaSq K N lam →
      fockB f (rE K N N a a' v) = fockB f (rE K N N a a' p) := by
    intro a a' f hf
    rw [← hwD_fockB_rE a' a f v, ← hwD_fockB_rE a' a f p]
    exact h _ (hmem _ _ f hf)
  constructor
  · intro a a' haa
    apply hwD_sep lam _ (hmem _ _ v hv)
    intro y hy
    rw [fockB_comm, key _ _ y hy, hp.1 a a' haa, lb_fockB_zero_right]
  · intro a
    have h0 : rE K N N (iC hN a) (iC hN a) v - (sg.natW a : K) • v = 0 := by
      apply hwD_sep lam _ (Submodule.sub_mem _ (hmem _ _ v hv) (Submodule.smul_mem _ _ hv))
      intro y hy
      rw [lb_fockB_sub_left, fockB_comm, key _ _ y hy, hp.2 a, lb_fockB_smul_right, fockB_comm _ y,
        lb_fockB_smul_right, h y hy, sub_self]
    exact sub_eq_zero.mp h0
end Formalism.L2.Ker
