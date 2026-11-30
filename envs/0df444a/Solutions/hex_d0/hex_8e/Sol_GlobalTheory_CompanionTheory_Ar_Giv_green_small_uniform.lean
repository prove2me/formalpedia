-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.green_small_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:56.380461+00:00
-- url     : https://prove2.me/submissions/8cf17994-9752-4700-991e-f49965513f60

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
import Theorems.hex_95.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_mInt_sub_const
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ell_eq
import Theorems.hex_7b.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Giv_errE_eq
import Theorems.hex_6e.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_green_integrable
import Theorems.hex_ea.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_green_small_core
import Theorems.hex_51.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fixedMember_base
import Theorems.hex_23.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_isPosPot_186652998a19
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : GroundTheory.Heights₂.Heights.AnalyticLimit.UniformIntegrability.Statement → TailBoundStatement → ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas (e + 1) X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X), IsPotential A Θ → IsPosPot A Θ → IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) → ∀ (L' : LocPot X) (v : X → X → ℂ) (Dg : Set X), IsPotential A L' → IsSection A L' v → IsSNC A L' v ![1] ![Dg] → IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg) → ∀ (th : Fin (e + 1) → LocPot X) (ph : Fin (e + 1) → X → ℝ) (phT : Fin (e + 1) → ℝ → X → ℝ) (C₅ C t₀ : ℝ), (∀ i, IsSingWeight A L s (th i) (ph i) C₅) → (∀ i, IsRegFamily A Θ L s (th i) (ph i) (phT i) C t₀) → ∀ η : ℝ, 0 < η → ∃ ε₀ t₁ : ℝ, 0 < ε₀ ∧ 0 < t₁ ∧ ∀ ε t : ℝ, 0 < ε → ε ≤ ε₀ → 0 < t → t ≤ t₁ → Integrable (GroundTheory.Heights₂.Heights.AnalyticLimit.greenEp L' v ε) (maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ)) ∧ ∫ y, GroundTheory.Heights₂.Heights.AnalyticLimit.greenEp L' v ε y ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) ≤ η := by
  intro hUI hTB e X _ _ _ _ _ A Θ L s n m W hΘ hpos hL hs hsnc hnorm L' v Dg hL' hv hsncv hsncsv
    th ph phT C₅ C t₀ hWt hR η hη
  have hbase := fun i => fixedMember_base A Θ L s (th i) (ph i) (phT i) C₅ C t₀ hΘ hpos hnorm
    (hWt i) (hR i)
  choose t₂ ht₂ ht₂0 hb using hbase
  obtain ⟨t₁, ht₁, hle⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ i, t₁ ≤ t₂ i :=
    ⟨Finset.univ.inf' Finset.univ_nonempty t₂, (Finset.lt_inf'_iff _).2 fun i _ => ht₂ i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hB1 := fun i => hb i t₁ ht₁ (hle i)
  have hle₀ : ∀ i t, t ≤ t₁ → t ≤ t₀ := fun i t h => h.trans ((hle i).trans (ht₂0 i))
  obtain ⟨ε₀, t₃, hε₀, ht₃, ht₃₁, hmain⟩ := green_small_core hUI hTB A Θ L s m W hΘ hpos hL hs hsnc
    hnorm L' v Dg hL' hv hsncv hsncsv (fun a => th a + LocPot.ofFun (phT a t₁) + Θ)
    (fun a t y => phT a t y - phT a t₁ y - C * epsT C t₁)
    (fun a y => ph a y - phT a t₁ y - C * epsT C t₁) C (|C₅| + |C| + 1) t₁
    (by positivity) ht₁ (fun a => (hB1 a).1) (fun a => (hB1 a).2.2.1) (fun a => (hB1 a).2.1)
    (fun a x z hz => hz.2) (fun a t ht htt => (hB1 a).2.2.2 t ht htt)
    (fun a t ht htt y hy => by
      obtain ⟨-, -, h3, -⟩ := (hR a).2.2 t ht (hle₀ a t htt)
      have := h3 y hy
      linarith)
    (fun a t ht htt y hy hr => by
      obtain ⟨-, -, -, -, -, h6, -⟩ := (hR a).2.2 t ht (hle₀ a t htt)
      have := h6 y hy (by rw [← ell_eq]; exact hr)
      rw [errE_eq]
      linarith)
    (fun a t t' ht htt htt' y => by
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := (hR a).2.2 t ht (hle₀ a t (htt.trans htt'))
      have := h8 t' htt (hle₀ a t' htt') y
      rw [errE_eq]
      linarith)
    η hη
  refine ⟨min ε₀ 1, t₃, lt_min hε₀ one_pos, ht₃, fun ε t hε hεle ht htle => ?_⟩
  have htt₁ : t ≤ t₁ := htle.trans ht₃₁
  have hΦ := fun i => hb i t ht (htt₁.trans (hle i))
  obtain ⟨hint, heq⟩ := green_integrable A L' v ![1] ![Dg] hL' hv hsncv
    (fun i => th i + LocPot.ofFun (phT i t) + Θ) (fun i => (hΦ i).1)
    (fun i => TailBoundAlt.isPsh_of_isPosPot A _ (hΦ i).2.2.1) hε (hεle.trans (min_le_right _ _))
  refine ⟨hint, ?_⟩
  rw [heq, ← mInt_sub_const A _ (fun i => potForm (th i + LocPot.ofFun (phT i t₁) + Θ)
    (fun y => phT i t y - phT i t₁ y - C * epsT C t₁)) (fun _ => C * epsT C t₁) (fun i x z => ?_)]
  · exact hmain ε t hε (hεle.trans (min_le_left _ _)) ht htle
  · show (th i).φ x z + phT i t₁ z + Θ.φ x z + (phT i t z - phT i t₁ z - C * epsT C t₁) =
      (th i).φ x z + phT i t z + Θ.φ x z - C * epsT C t₁
    ring
end GlobalTheory.CompanionTheory.Ar.Giv
