-- Prove2me | solution 1 for GlobalTheory.CoinvIrr.std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:38:54.700905+00:00
-- url     : https://prove2.me/submissions/092675bb-6300-4e0f-aff7-83c55a1a394b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatTransverseLagrangiaStatement
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitaryStatement
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExistsStatement
import Definitions.hex_68.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropicStatement
import Definitions.hex_c9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSupportVanishingIdealStatement
import Definitions.hex_4b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosedStatement
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicSubspaceInvariantSchwartz
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_01.hex_3d.Thm_GlobalTheory_T_schwartz_submodule_support_closed
import Theorems.hex_7d.hex_37.Thm_GlobalTheory_T_schwartz_support_vanishing_ideal
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CoinvIrr
namespace GlobalTheory.CoinvIrr
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (ψ0 : AddChar k ℂ) (hc : Continuous ψ0)
    (hn : ∀ x : k, ‖ψ0 x‖ = 1) (h1 : ψ0 ≠ 1) (I : Set (Y × Y')) (S : Submodule ℂ (Matrix Y Y' k → ℂ))
    (hS : S ≤ GlobalTheory.WeilM.SB (Matrix Y Y' k))
    (hN : ∀ z : Matrix Y Y' k, (∀ r q, (r, q) ∉ I → z r q = 0) → ∀ φ ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k),
      (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ t) - φ ∈ S)
    (hT : ∀ x : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → x r q = 0) → ∀ φ ∈ S, (fun t => φ (t + x)) ∈ S)
    (hM : ∀ z : Matrix Y Y' k, ∀ φ ∈ S, (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ t) ∈ S)
    (φ₀ : Matrix Y Y' k → ℂ) (h0 : φ₀ ∈ S)
    (hne : φ₀ ∉ Submodule.span ℂ {f | ∃ z : Matrix Y Y' k, (∀ r q, (r, q) ∉ I → z r q = 0) ∧
      ∃ φ' ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), f = (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ' t) - φ'}) :
    S = GlobalTheory.WeilM.SB (Matrix Y Y' k) := by
  have hspan : Submodule.span ℂ {f | ∃ z : Matrix Y Y' k, (∀ r q, (r, q) ∉ I → z r q = 0) ∧
      ∃ φ' ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), f = (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ' t) - φ'} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro f ⟨z, hz, φ', hφ', rfl⟩
    exact hN z hz φ' hφ'
  obtain ⟨t₀, ht₀, hne'⟩ : ∃ t₀ : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t₀ r q = 0) ∧ φ₀ t₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (GlobalTheory.T.schwartz_support_vanishing_ideal ψ0 hc hn h1 I φ₀ (hS h0) hcon)
  exact GlobalTheory.T.schwartz_submodule_support_closed ψ0 hc hn h1 I S hS (fun φ hφ hv => hspan (GlobalTheory.T.schwartz_support_vanishing_ideal ψ0 hc hn h1 I φ hφ hv)) hT hM φ₀ h0 t₀ ht₀ hne'
end GlobalTheory.CoinvIrr
