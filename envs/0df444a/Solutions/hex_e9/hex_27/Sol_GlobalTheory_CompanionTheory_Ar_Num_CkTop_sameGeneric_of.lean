-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.CkTop.sameGeneric_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:30:08.846773+00:00
-- url     : https://prove2.me/submissions/1f7dffe9-6680-4201-9a56-83d6d39556e4

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_ee.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
import Definitions.hex_95.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLatticeStatement
import Definitions.hex_72.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFactsStatement
import Definitions.hex_29.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelComparisonStatement
import Definitions.hex_6f.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChernStatement
import Definitions.hex_b7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelStatement
import Definitions.hex_22.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHoldsStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_ed.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelRefinementExistsStatement
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplitStatement
import Definitions.hex_0c.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DescentRelationsFromModels
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_84.hex_27.Thm_GroundTheory_Global_Elliptic_ELL_map_one
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_be.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IsChowFormCycle_ne_zero_b5ee6986b005
import Theorems.hex_d1.hex_72.Thm_PositivityTheory_Xgn_A_s_blowupfibre_hfam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.CkTop
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {x : (Σ k, ι k) → Ω} {d : ℕ}
  {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ}
  {p : ℕ} {w : O} {χ : Sg → F → O} {φ : Equiv.Perm Sg} {D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s}
namespace GlobalTheory.CompanionTheory.Ar.Num.CkTop
theorem _root_.solution (hp : p.Prime) (hfam : IsLatticeFamily O x p w χ φ D)
    (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (Fin (r τ) → Ω))
    (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (Fin (s τ) → Ω))
    (hb : HasBundles O x D Lie W Om OmHT) :
    ∀ τ, SameGeneric O x (Lie τ) (W τ) ∧ SameGeneric O x (Om τ) (OmHT τ) := by
  have hw0 : w ≠ 0 := by
    obtain ⟨u, hu, hw⟩ := hfam.char.2.1
    intro h
    rw [h, zero_pow (by have := hp.two_le; omega)] at hw
    rcases mul_eq_zero.1 hw.symm with h' | h'
    · exact hu.ne_zero h'
    · exact hfam.char.1 h'
  intro τ
  constructor
  · intro c hc
    obtain ⟨h1, h2, -, -⟩ := hb τ c hc
    have hB := ((hfam.base c hc).incl τ)
    refine ⟨fun v hv => ⟨1, one_ne_zero, ?_⟩, fun v hv => ⟨w, hw0, ?_⟩⟩
    · rw [map_one, one_smul, h2]; rw [h1] at hv; exact hB.1 hv
    · rw [h1]; rw [h2] at hv; exact hB.2.1 hv
  · intro c hc
    obtain ⟨-, -, h3, h4⟩ := hb τ c hc
    have hB := ((hfam.base c hc).incl τ)
    refine ⟨fun v hv => ⟨w, hw0, ?_⟩, fun v hv => ⟨1, one_ne_zero, ?_⟩⟩
    · rw [h4]; rw [h3] at hv; exact hB.2.2.2 hv
    · rw [map_one, one_smul, h3]; rw [h4] at hv; exact hB.2.2.1 hv
end GlobalTheory.CompanionTheory.Ar.Num.CkTop
