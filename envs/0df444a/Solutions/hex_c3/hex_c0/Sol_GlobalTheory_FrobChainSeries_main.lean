-- Prove2me | solution 1 for GlobalTheory.FrobChainSeries.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:50.671628+00:00
-- url     : https://prove2.me/submissions/eb13078c-a786-4d7d-ba76-a1642a449b3e

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue
import Theorems.hex_02.hex_7c.Thm_GlobalTheory_FrobChainSeries_dvd_of_limit
import Theorems.hex_e2.hex_ad.Thm_GlobalTheory_FrobChainSeries_chain_dvd
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_FrobChainSeries_one_le_norm_of_isUnit
import Theorems.hex_5d.hex_01.Thm_GlobalTheory_FrobChainSeries_eval_eq
import Theorems.hex_88.hex_d1.Thm_GlobalTheory_AinfK_complete_single
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_b9.hex_5e.Thm_GlobalTheory_AinfK_isUnit_iff_red
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_Per_AinfComplete_summ_of_precomplete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory.FrobChainSeries
namespace GlobalTheory.FrobChainSeries
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (ω : ℕ → AK K) (G : PowerSeries ↥(OL K)) (u : ℕ → OC l),
    (∀ n, frobq K (ω (n + 1)) = ω n) → (∀ n, ‖((thetaK K (ω n) : OC l) : ℂ_[l])‖ < 1) →
    (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * thetaK K (ω n) ^ i : OC l) : ℂ_[l])) (u n : ℂ_[l])) →
    ∃ y : ℕ → AK K, (∀ n, frobq K (y (n + 1)) = y n) ∧ (∀ n, thetaK K (y n) = u n) ∧
      ∀ M : ℕ, ω 0 ^ M ∣ y 0 - ∑ j ∈ Finset.range M, inO K (PowerSeries.coeff j G) * ω 0 ^ j := by
  intro l _ K ω G u hω hθ hS
  have hnu : ¬ IsUnit (red K (ω 0)) := fun h =>
    absurd (hθ 0) (not_lt.2 (one_le_norm_of_isUnit (((isUnit_iff_red _).2 h).map (thetaK K))))
  haveI := complete_single hnu
  obtain ⟨L, hL⟩ := GlobalTheory.Per.AinfComplete.summ_of_precomplete (ω 0) (fun i => inO K (PowerSeries.coeff i G))
  let r := Function.surjInv (frobq_bijective K).2
  have hy : ∀ n, frobq K (r^[n + 1] L) = r^[n] L := fun n => by
    rw [Function.iterate_succ_apply']
    exact Function.surjInv_eq (frobq_bijective K).2 _
  have hd := chain_dvd (frobq K).toRingHom (frobq_bijective K) (inO K) (frobq_inO K) ω (fun n => r^[n] L)
    (fun j => PowerSeries.coeff j G) hω hy (dvd_of_limit (ω 0) L _ hL)
  exact ⟨fun n => r^[n] L, hy, fun n => eval_eq (thetaK K) (inO K) (intToOC K) (thetaK_inO (K := K)) (ω n) _ _ (u n)
    (hθ n) (hS n) (hd n), hd 0⟩
end GlobalTheory.FrobChainSeries
