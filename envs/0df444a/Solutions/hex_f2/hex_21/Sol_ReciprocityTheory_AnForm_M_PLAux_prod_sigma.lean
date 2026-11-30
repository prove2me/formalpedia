-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.prod_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:44.214961+00:00
-- url     : https://prove2.me/submissions/129de9be-899f-4418-a48b-c345b72f7e67

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
omit [TopologicalSpace X] [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution {r n : ℕ} (σ : Fin r → Option (Fin n)) (m : Fin r → ℕ) (z : Fin n → ℂ)
    (g : Fin r → ℂ) (hg : ∀ k, g k = (σ k).elim 1 (fun i => z i ^ m k)) :
    ∏ k, g k = ∏ i, z i ^ ((∑ k, if σ k = some i then m k else 0 : ℕ) : ℤ) := by
  simp_rw [hg]
  have h1 : ∀ k, (σ k).elim 1 (fun i => z i ^ m k) = ∏ i, (if σ k = some i then z i ^ m k else 1) := by
    intro k
    cases h : σ k with
    | none => simp
    | some j => simp [Finset.prod_ite_eq]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp
end ReciprocityTheory.AnForm.M.PLAux
