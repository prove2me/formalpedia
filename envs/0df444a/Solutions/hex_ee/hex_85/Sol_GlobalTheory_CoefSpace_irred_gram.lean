-- Prove2me | solution 1 for GlobalTheory.CoefSpace.irred_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:17:57.107578+00:00
-- url     : https://prove2.me/submissions/2c1f56f6-e7e1-4c97-b85d-6edf528e3ab3

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Theorems.hex_ec.hex_bd.Thm_GlobalTheory_CoefSpace_conj_UH
import Theorems.hex_ca.hex_84.Thm_GlobalTheory_CoefSpace_rhoK_mul
import Theorems.hex_ae.hex_a2.Thm_GlobalTheory_CoefSpace_rhoK_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_8f.Thm_GlobalTheory_CoefIrred_vv_irreducible_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Matrix
namespace GlobalTheory.CoefSpace
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ)
    (U : Submodule ℂ (VV ℂ lam))
    (hU : ∀ g : ι → GL (Fin n) ℂ, (∀ τ, (g τ : Matrix (Fin n) (Fin n) ℂ) ∈ Formalism.QuantumDeterminants.UH (gramOf B τ)) →
      ∀ x ∈ U, rhoK lam g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hinv : ∀ x : VV ℂ lam, rhoK lam B⁻¹ (rhoK lam B x) = x := fun x => by
    rw [rhoK_mul, inv_mul_cancel, rhoK_one]
  have hst := GlobalTheory.CoefIrred.vv_irreducible_unitary _ _ lam (U.comap (rhoK lam B⁻¹)) fun k hk x hx => by
    have := hU (B⁻¹ * k * B) (fun τ => conj_UH (B := B τ) (hk τ)) _ (Submodule.mem_comap.1 hx)
    rw [rhoK_mul, mul_inv_cancel_right, ← rhoK_mul] at this
    exact Submodule.mem_comap.2 this
  rcases hst with h | h
  · left
    refine eq_bot_iff.2 fun x hx => ?_
    have h1 : rhoK lam B x ∈ U.comap (rhoK lam B⁻¹) := by
      rw [Submodule.mem_comap, hinv]
      exact hx
    rw [h, Submodule.mem_bot] at h1
    have h2 := hinv x
    rw [h1, map_zero] at h2
    exact (Submodule.mem_bot ℂ).2 h2.symm
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have h1 : rhoK lam B x ∈ U.comap (rhoK lam B⁻¹) := by
      rw [h]
      exact Submodule.mem_top
    rwa [Submodule.mem_comap, hinv] at h1
end GlobalTheory.CoefSpace
