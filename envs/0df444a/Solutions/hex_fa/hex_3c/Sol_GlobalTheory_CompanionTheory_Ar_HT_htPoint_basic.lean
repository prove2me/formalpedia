-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.htPoint_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:37.949496+00:00
-- url     : https://prove2.me/submissions/bb664ec8-9cd2-47d8-aa12-8c11a3b35186

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Theorems.hex_53.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_ht_surjective
import Theorems.hex_6d.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_T_lattice
import Theorems.hex_51.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_T_stable
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_ht_eigProj
import Theorems.hex_d5.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a
import Theorems.hex_55.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_omHT_eq
import Theorems.hex_1c.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_dualLat_flip
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_two_mul_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) [IsAlgClosed C] [CharZero C] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (κ : O) (N : ℕ) (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (Ω : Type) [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω] (P : HTPoint C O c κ N V Ω), Function.Surjective P.ht ∧ P.T.IsLattice C ∧ (∀ (a : 𝓞 E), ∀ x ∈ P.T, P.ρ a x ∈ P.T) ∧ (∀ (σ : E →+* C) x, P.ht (eigProj P.ρ σ x) = eigProj P.ρΩ σ (P.ht x)) ∧ P.om'.IsLattice C ∧ (∀ σ : E →+* C, P.omHT σ = (eigQuot P.ρ σ P.T).map (P.ht.restrictScalars O)) ∧ dualLat P.e.flip P.T = P.T ∧ 2 * Module.finrank C Ω = Module.finrank C V := by
  intro C _ v O _ _ _ _ _ E _ _ c _ κ N V _ _ _ _ Ω _ _ _ _ P
  exact ⟨PtBasic.ht_surjective P, PtBasic.T_lattice P, PtBasic.T_stable P, PtBasic.ht_eigProj P,
    PtBasic.om'_lattice P, PtBasic.omHT_eq P, PtBasic.dualLat_flip P, PtBasic.two_mul_finrank P⟩
end GlobalTheory.CompanionTheory.Ar.HT
