-- Prove2me | solution 1 for GlobalTheory.HoweFlipPair.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:42.154588+00:00
-- url     : https://prove2.me/submissions/c1d7742d-270b-41f7-b600-79a8b5cb663c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_HoweFlipPair_isSmoothChar_chi
import Theorems.hex_7f.hex_da.Thm_P2M_GlobalTheory_HoweFlipPair_isAdmissible_twist__a8ff20f34dc1
import Theorems.hex_58.hex_77.Thm_GlobalTheory_HoweFlipPair_isAdmissible_comp_invT
import Theorems.hex_4d.hex_20.Thm_GlobalTheory_HoweFlipPair_thetaPair_flip
import Theorems.hex_39.hex_af.Thm_GlobalTheory_HoweFlipPair_isSmooth_of_pair
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_HoweBridge_invT_invT
import Theorems.hex_58.hex_72.Thm_GlobalTheory_HoweBridge_irr_comp
import Theorems.hex_1c.hex_b8.Thm_GlobalTheory_HoweBridge_irr_twist
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_bc.hex_4b.Thm_GlobalTheory_T_howe_duality_of_minguez
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_smoothContragredient_irreducible_and_reflexive
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_T_theta_pair_contragredient_quotient
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
open GlobalTheory.HoweFlipPair
namespace GlobalTheory.HoweFlipPair
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν α : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU ν → GlobalTheory.KSplit.IsSmU α →
    ∀ (U V V' : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      (π : Representation ℂ (GL (Fin d) k) U) (ρ : Representation ℂ (GL (Fin n) k) V) (ρ' : Representation ℂ (GL (Fin n) k) V'),
      π.IsIrreducible → GlobalTheory.PRep.IsAdmissible π → ρ.IsIrreducible → ρ'.IsIrreducible →
      ∀ (P : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] U →ₗ[ℂ] V) (P' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] U →ₗ[ℂ] V'),
        P ≠ 0 → P' ≠ 0 →
        (∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Ψ Ψ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)),
          (Ψ' : Matrix (Fin n) (Fin d) k → ℂ) = GlobalTheory.SplitFlip.omB ν α g h Ψ → ∀ u, P Ψ' (π h u) = ρ g (P Ψ u)) →
        (∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Ψ Ψ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)),
          (Ψ' : Matrix (Fin n) (Fin d) k → ℂ) = GlobalTheory.SplitFlip.omB ν α g h Ψ → ∀ u, P' Ψ' (π h u) = ρ' g (P' Ψ u)) →
        Nonempty (ρ.Equiv ρ') := by
  intro hK k _ _ _ _ n d ν α hν hα U V V' _ _ _ _ _ _ π ρ ρ' hπi hπa hρi hρ'i P P' hP0 hP'0 hP hP'
  have HD := GlobalTheory.T.howe_duality_of_minguez hK.minguezThetaGL
  have hνs : IsSmoothChar ν := hν.1
  have hαs : IsSmoothChar α := hα.1
  have hχ := isSmoothChar_chi (k := k) d hνs hαs
  have hsurj : Function.Surjective (SplitFlip.invT (k := k) (D := Fin d)) := fun g => ⟨SplitFlip.invT g, invT_invT g⟩
  have hπ'a : IsAdmissible (flipRep ν α π) := isAdmissible_twist' (isAdmissible_comp_invT hπa) hχ
  have hπ'i : (flipRep ν α π).IsIrreducible :=
    GlobalTheory.HoweBridge.irr_twist (GlobalTheory.HoweBridge.irr_comp _ hsurj hπi) _
  have hρs := isSmooth_of_pair hνs π ρ hρi P hP0 hP
  have hρ's := isSmooth_of_pair hνs π ρ' hρ'i P' hP'0 hP'
  have hq := GlobalTheory.T.theta_pair_contragredient_quotient k n d ν V U ρ (flipRep ν α π) hνs hπ'a (thetaPair_flip π ρ P hP0 hP)
  have hq' := GlobalTheory.T.theta_pair_contragredient_quotient k n d ν V' U ρ' (flipRep ν α π) hνs hπ'a (thetaPair_flip π ρ' P' hP'0 hP')
  have hc := GlobalTheory.T.smoothContragredient_irreducible_and_reflexive (GL (Fin d) k) (GlobalTheory.ThetaLiftGL.compactOpen_basis k d) U U _ _ hπ'a hπ'a
  exact (HD k n d ν hνs).2 V V' _ ρ ρ' (contra (flipRep ν α π)) hρs hρi hρ's hρ'i
    (isSmooth_contra _) (hc.1 hπ'i) hq hq'
end GlobalTheory.HoweFlipPair
