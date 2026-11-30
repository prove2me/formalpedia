-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tail_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:53.998133+00:00
-- url     : https://prove2.me/submissions/3d92a64e-c1e9-4455-b44a-a4a6ddf62489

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
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_congr
import Theorems.hex_ea.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_mono
import Theorems.hex_17.hex_c2.Thm_GlobalTheory_T_uniform_energy_bound_of_section
import Theorems.hex_23.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_isPosPot_186652998a19
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (hTB : TailBoundStatement) {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (A : FinHolAtlas n Y) (L : LocPot Y) (s : Y → Y → ℂ) {r : ℕ}
    (m : Fin r → ℕ) (W : Fin r → Set Y) (hL : IsPotential A L) (hs : IsSection A L s)
    (hsnc : IsSNC A L s m W) (hnorm : ∀ y, logNormSec L s y ≤ 0) (P : Fin n → LocPot Y)
    (Om : LocPot Y) (hP : ∀ i, IsPotential A (P i)) (hPp : ∀ i, IsPosPot A (P i))
    (hOm : IsPotential A Om) (hOmp : IsPosPot A Om) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ b : ℕ, b ≤ n → ∀ (uu : Fin n → Y → ℝ) (T : Fin n → LocPot Y),
      (∀ i, A.Smooth (uu i)) → (∀ i, IsPsh A (P i + LocPot.ofFun (uu i))) →
      (∀ i, ∀ y ∉ bdry s, -C₁ * Real.log (rW L s y) ≤ uu i y ∧ uu i y ≤ 0) →
      (∀ i : Fin n, (i : ℕ) < b → ∀ x y, (T i).φ x y = (P i).φ x y + uu i y) →
      (∀ i : Fin n, ¬ (i : ℕ) < b → ∀ x y, (T i).φ x y = Om.φ x y) →
      TailLogBound A (bdry s)ᶜ (rW L s) T CE := by
  classical
  have h : ∀ b : ℕ, _ := fun b : ℕ =>
    GlobalTheory.T.uniform_energy_bound_of_section hTB A (fun i : Fin n => if (i : ℕ) < b then P i else Om) L s m W C₁
      (fun i => by split_ifs; exacts [hP i, hOm])
      (fun i => by split_ifs; exacts [hPp i, hOmp]) hL hs hsnc hnorm hC₁
  choose CE hCE0 hCE using h
  refine ⟨∑ b ∈ Finset.range (n + 1), CE b, Finset.sum_nonneg fun i _ => hCE0 i,
    fun b hb uu T hu hpsh hbd h1 h2 => ?_⟩
  refine tailLogBound_mono _ _ _ _
    (Finset.single_le_sum (f := CE) (fun i _ => hCE0 i) (Finset.mem_range.2 (by omega)))
    (hCE b (fun i => if (i : ℕ) < b then uu i else fun _ => 0) T ?_ ?_ ?_ ?_)
  · intro i
    split_ifs
    · exact hu i
    · exact fun _ => contDiffOn_const
  · intro i
    split_ifs
    · exact hpsh i
    · exact isPsh_congr A (P := Om) (fun x z hz => hz.1) (fun x z => add_zero _)
        (TailBoundAlt.isPsh_of_isPosPot A _ hOmp)
  · intro i y hy
    split_ifs
    · exact hbd i y hy
    · have hlog : 0 ≤ Real.log (rW L s y) :=
        Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (rW_ge L s hnorm y))
      have : -C₁ * Real.log (rW L s y) ≤ 0 := by nlinarith
      exact ⟨this, le_rfl⟩
  · intro i x y
    by_cases hi : (i : ℕ) < b
    · simp only [hi, if_true]
      exact h1 i hi x y
    · simp only [hi, if_false, add_zero]
      exact h2 i hi x y
end GlobalTheory.CompanionTheory.Ar.Giv
