-- Prove2me | solution 1 for GlobalTheory.LatBC.bc_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T23:44:00.177551+00:00
-- url     : https://prove2.me/submissions/9e203548-384a-4bfe-b33f-0bfbf6fd18fb

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Theorems.hex_5d.hex_a4.Thm_GlobalTheory_LatBC_bc_tprod
import Theorems.hex_66.hex_b6.Thm_GlobalTheory_LatBC_of_basis
import Theorems.hex_44.hex_1a.Thm_GlobalTheory_LatBC_exists_bases
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC
namespace GlobalTheory.LatBC
theorem _root_.solution {O K : Type} [CommRing O] [IsDomain O] [Field K] (φ : O →+* K) (N : ℕ) {ι : Type} [Fintype ι]
    (lam : ι → ℕ → ℕ) (hφ : Function.Injective φ) :
    Function.Injective (bc φ N lam) ∧
      (∀ (n : ℕ) (x : Fin n → NablaT O N lam), LinearIndependent O x →
        LinearIndependent K fun a => bc φ N lam (x a)) ∧
      Submodule.span K (Set.range (bc φ N lam)) = ⊤ := by
  choose P hP BO BK h using fun τ => exists_bases φ N hφ (res N (lam τ))
  refine of_basis φ hφ (bc φ N lam) (Basis.piTensorProduct BO) (Basis.piTensorProduct BK) fun p => ?_
  rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, bc_tprod]
  congr 1
  funext τ
  exact h τ (p τ)
end GlobalTheory.LatBC
