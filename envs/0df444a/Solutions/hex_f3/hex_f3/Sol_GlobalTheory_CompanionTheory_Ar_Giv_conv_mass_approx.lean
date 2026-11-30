-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.conv_mass_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:07.6738+00:00
-- url     : https://prove2.me/submissions/70284eb6-fff4-41d8-8eb5-ff6c0e8b4d04

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (th : Fin e → LocPot X) (u : Fin e → X → ℝ) (Θ : LocPot X), (∀ i, IsPotential A (th i)) → IsPotential A Θ → (∀ i, A.Smooth (u i)) → (∀ i, IsPsh A (th i + LocPot.ofFun (u i) + Θ)) → (maMeasure A (fun i => th i + LocPot.ofFun (u i) + Θ) Set.univ).toReal = mInt A (fun i => th i + Θ) (fun _ => 1) := by
  intro e X _ _ _ _ _ A th u Θ hth hΘ hu hpsh
  have hpot : ∀ i, IsPotential A (th i + LocPot.ofFun (u i) + Θ) := fun i =>
    isPotentialAdd A _ _ (isPotentialAdd A _ _ (hth i) (isPotential_ofFun A _ (hu i))) hΘ
  obtain ⟨hfin, hint⟩ := maMeasure_thm A _ hpot hpsh
  have h1 := hint (fun _ => 1) measurable_const
  have hI : MIntegrable A (fun i => th i + LocPot.ofFun (u i) + Θ) (fun _ => 1) :=
    h1.1.2 (integrable_const 1)
  have hm := h1.2 hI
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at hm
  rw [← hm, ← massIndep A (fun i => th i + Θ) u (fun i => isPotentialAdd A _ _ (hth i) hΘ) hu]
  have hD : ∀ j, locDens A (fun i => th i + LocPot.ofFun (u i) + Θ) j =
      locDens A (fun i => th i + Θ + LocPot.ofFun (u i)) j := by
    intro j
    funext y
    unfold locDens
    congr 1
    funext i y'
    show (th i).φ _ _ + u i _ + Θ.φ _ _ = (th i).φ _ _ + Θ.φ _ _ + u i _
    ring
  unfold mInt integralWith
  simp only [hD]
end GlobalTheory.CompanionTheory.Ar.Giv
