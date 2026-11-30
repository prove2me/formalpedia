-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tailEnergyStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:14:19.518753+00:00
-- url     : https://prove2.me/submissions/3e24680a-4d3e-4a55-a600-56919c2a3cda

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Theorems.hex_1f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_pullPsh
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong
import Theorems.hex_0a.hex_18.Thm_ReciprocityTheory_AnForm_M_projLine_continuous_of_smooth
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_55.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_cons_pot
import Theorems.hex_90.hex_4f.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_lower
import Theorems.hex_ac.hex_0f.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_nonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (B : ∀ k, FinHolAtlas e (W k)) (hB : ∀ k, HoloMap (B k) A Subtype.val)
    (hL : IsPotential A L) (hs : IsSection A L s) (hsnc : IsSNC A L s m W)
    (P : LocPot X) (hP : IsPotential A P) (hPp : IsPsh A P) (C : ℝ) (hC : 0 ≤ C)
    (hCL : IsPsh A (P.rsmul C + L))
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (hΦp : ∀ i, IsPsh A (Φ i))
    (v : X → ℝ) (hv : A.Smooth v) (M : ℝ) (hvb : ∀ y, -M - 1 ≤ v y ∧ v y ≤ 0) :
    mInt A (Fin.cons P Φ) (logNormSec L s) - (M + 1) * (∑ k, (m k : ℝ) *
        mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val) (fun _ => 1) +
        C * mInt A (Fin.cons P Φ) (fun _ => 1)) ≤
      mInt A (Fin.cons (P + LocPot.ofFun v) Φ) (logNormSec L s) := by
  have hI : ∀ Ψ : Fin (e + 1) → LocPot X, (∀ i, IsPotential A (Ψ i)) →
      MIntegrable A Ψ (logNormSec L s) := fun Ψ hΨ => logNormIntegrable A L s m W hL hs hsnc Ψ hΨ
  have hvc : Continuous v := projLine_continuous_of_smooth A hv
  have hvpot := isPotential_ofFun A v hv
  have hadd := mIntAdd A P (LocPot.ofFun v) Φ hP hvpot hΦ (logNormSec L s)
    (hI _ (cons_pot A _ P Φ hP hΦ)) (hI _ (cons_pot A _ _ Φ hvpot hΦ))
  have hpl := poincareLelong A L s m W B hL hs hsnc hB v hv Φ hΦ
  have hW : ∀ k, -(M + 1) * mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val)
      (fun _ => 1) ≤ mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val)
      (v ∘ Subtype.val) := by
    intro k
    haveI : CompactSpace (W k) :=
      isCompact_iff_compactSpace.mp (SimpleNormalCrossingSliceCharts.isClosed_divisorComponent A L s m W hsnc k).isCompact
    have hsm : (B k).Smooth (v ∘ Subtype.val) :=
      (pullPsh A (B k) Subtype.val (hB k) L Set.univ v isOpen_univ hL).1 hv
    exact mInt_lower (B k) _ (fun i => isPotentialPullback A (B k) Subtype.val (hB k) (Φ i) (hΦ i))
      (fun i => (pullPsh A (B k) Subtype.val (hB k) (Φ i) Set.univ v isOpen_univ (hΦ i)).2.1 (hΦp i))
      _ (projLine_continuous_of_smooth (B k) hsm) (M + 1) (fun y => by
        simp only [Function.comp]; linarith [(hvb y.1).1])
  have hCLi : mInt A (Fin.cons L Φ) v ≤ C * ((M + 1) * mInt A (Fin.cons P Φ) (fun _ => 1)) := by
    have hPC := isPotentialRsmul A C P hP
    have ha := mIntAdd A (P.rsmul C) L Φ hPC hL hΦ v
      (mIntegrableCont A _ (cons_pot A _ _ Φ hPC hΦ) v hvc)
      (mIntegrableCont A _ (cons_pot A _ _ Φ hL hΦ) v hvc)
    have hr := mIntRsmul A C P Φ hP hΦ v
    have hn := mInt_nonpos A (Fin.cons (P.rsmul C + L) Φ)
      (cons_pot A _ _ Φ (isPotentialAdd A _ _ hPC hL) hΦ) (cons_pot A _ _ Φ hCL hΦp) v hvc
      (fun y => (hvb y).2)
    have hlo := mInt_lower A (Fin.cons P Φ) (cons_pot A _ _ Φ hP hΦ) (cons_pot A _ _ Φ hPp hΦp)
      v hvc (M + 1) (fun y => by linarith [(hvb y).1])
    rw [ha, hr] at hn
    have := mul_le_mul_of_nonneg_left hlo hC
    linarith
  rw [hadd, hpl]
  have hsum : -(M + 1) * ∑ k, (m k : ℝ) * mInt (B k)
      (fun i => (Φ i).pullback Subtype.val continuous_subtype_val) (fun _ => 1) ≤
      ∑ k, (m k : ℝ) * mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val)
        (v ∘ Subtype.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hm : (0 : ℝ) ≤ m k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (hW k) hm
    linarith
  linarith
end GlobalTheory.CompanionTheory.Ar.Giv
