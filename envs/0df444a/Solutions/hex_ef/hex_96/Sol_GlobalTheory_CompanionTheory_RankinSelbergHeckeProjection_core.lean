-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:53.761074+00:00
-- url     : https://prove2.me/submissions/9f365c19-83f7-42d6-8e50-cf81cb92125d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution {G : Type*} [Group G] (P : G → G → ℂ) (cd : G → ℂ) (K : Subgroup G) (h : G)
    (hI : ∀ t u u', cd t * P (t * u) (t * u') = P u u')
    (hR1 : ∀ κ ∈ K, ∀ u u', P (u * κ) u' = P u u')
    (hR2 : ∀ κ ∈ K, ∀ u u', P u (u' * κ) = P u u')
    (hcd : ∀ κ ∈ K, cd κ = 1)
    (hcomm : ∀ κ ∈ K, κ * h = h * κ)
    {ι : Type*} (B : Finset ι) (t : ι → G) (t₀ t' w : G) (κ : ι → G)
    (hκ : ∀ b ∈ B, κ b ∈ K) (ht : ∀ b ∈ B, t b = κ b * t₀) (hw : w ∈ K) (ht' : t' = w * t₀ * w⁻¹)
    (lam lam' e : ℂ)
    (hs1 : ∑ b ∈ B, P (t b) h + P t' h = lam * P 1 h)
    (hs2 : ∑ b ∈ B, P 1 (h * t b) + P 1 (h * t') = lam' * P 1 h)
    (hz : P 1 (t₀⁻¹ * h) = e * P 1 (h * t'))
    (h0 : P 1 h ≠ 0) : lam = cd t₀⁻¹ * e * lam' := by
  have hm : ∀ k ∈ K, P (k * t₀) h = P t₀ h := fun k hk => by
    have := hI k t₀ h
    rwa [hcd k hk, one_mul, hcomm k hk, hR2 k hk] at this
  have hn : ∀ k ∈ K, P 1 (k * (h * t')) = P 1 (h * t') := fun k hk => by
    have := hI k 1 (h * t')
    rw [hcd k hk, one_mul, mul_one] at this
    have h2 := hR1 k hk 1 (k * (h * t'))
    rw [one_mul] at h2
    rw [← h2, this]
  have e1 : ∀ b ∈ B, P (t b) h = P t₀ h := fun b hb => by rw [ht b hb, hm _ (hκ b hb)]
  have e2 : P t' h = P t₀ h := by rw [ht', hR1 _ (K.inv_mem hw), hm _ hw]
  have e3 : ∀ b ∈ B, P 1 (h * t b) = P 1 (h * t') := fun b hb => by
    have hk : κ b * w⁻¹ ∈ K := K.mul_mem (hκ b hb) (K.inv_mem hw)
    have : h * t b = (κ b * w⁻¹) * (h * t') * w := by
      rw [ht b hb, ← mul_assoc (κ b * w⁻¹), hcomm _ hk, ht']
      group
    rw [this, hR2 _ hw, hn _ hk]
  have e4 := hI t₀⁻¹ t₀ h
  rw [inv_mul_cancel, hz] at e4
  rw [Finset.sum_congr rfl e1, e2, Finset.sum_const, nsmul_eq_mul] at hs1
  rw [Finset.sum_congr rfl e3, Finset.sum_const, nsmul_eq_mul] at hs2
  apply mul_right_cancel₀ h0
  rw [← hs1, ← e4, mul_assoc (cd t₀⁻¹ * e), ← hs2]
  ring
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
