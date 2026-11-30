-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.V_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:17.516346+00:00
-- url     : https://prove2.me/submissions/5f0497ab-1be9-4ab2-9b58-040460ff2bbc

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_charZero_of_hodgeCpt
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution (s : CMType H ⊕ CMType H) (q : Cpt 𝔐.ξ) (hq : unitAt 𝔐.ξ q ((∏ p ∈ S, p : ℕ) : Ω)) :
    𝔐.V s q = 𝔐.dR s q := by
  haveI := charZero_of_hodgeCpt 𝔐
  have hn : ¬ ∃ p ∈ S, InFibre 𝔐.ξ p q := by
    rintro ⟨p, hp, hin⟩
    apply hin
    obtain ⟨t, ht⟩ : p ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun p => p) hp
    have hp0 : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 (𝔐.S_prime p hp).ne_zero
    refine ⟨hp0, natCast_mem _ p, ?_⟩
    have e : (p : Ω)⁻¹ = t * ((∏ p ∈ S, p : ℕ) : Ω)⁻¹ := by
      have hN := hq.1
      rw [ht] at hN ⊢
      push_cast at hN ⊢
      have ht0 : (t : Ω) ≠ 0 := right_ne_zero_of_mul hN
      field_simp
    rw [e]
    exact mul_mem (natCast_mem _ t) hq.2.2
  exact if_neg hn
end GlobalTheory.CompanionTheory.Ar.Sandwich
