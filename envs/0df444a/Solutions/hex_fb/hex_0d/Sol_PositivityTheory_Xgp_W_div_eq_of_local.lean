-- Prove2me | solution 1 for PositivityTheory.Xgp.W.div_eq_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:02:49.634209+00:00
-- url     : https://prove2.me/submissions/5bb92b3c-0a26-4748-b290-7ca8d5ed0bcc

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_80.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagDiv
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_93.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrdOne
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMonoX
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_0d.hex_94.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockModel_imp_026d097ccef7
import Theorems.hex_a3.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalDivisor_divCycle_eq_ite_b6e2753e1eda
import Theorems.hex_44.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrderOne_length_eq_one_of_sat_49a382efb70e
import Theorems.hex_dd.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_multAt_eq_zero_of_not_le_a33d6d2519c2
import Theorems.hex_1e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_multAt_sup_span_eq_96e87095134c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg5
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
open GroundTheory.Heights₂.Heights.Inter
namespace PositivityTheory.Xgp.W
theorem _root_.solution {P Δ : Ideal (MRing ι)} (hPp : P.IsPrime) (hΔp : Δ.IsPrime) (hrel : IsRelevant Δ)
    (hPΔ : P ≤ Δ) {g h : MRing ι} (hgP : g ∉ P) (hhΔ : h ∉ Δ) (hgΔ : g ∈ Δ)
    (hsat : ∀ d ∈ Δ, ∃ u ∉ Δ, u * d ∈ P ⊔ Ideal.span {g})
    (key : ∀ W : Ideal (MRing ι), W.IsPrime → IsRelevant W → P ≤ W → ¬ Δ ≤ W →
      ∃ u v, u ∉ W ∧ v ∉ W ∧ u * g - v * h ∈ P) :
    divCycle P g = divCycle P h + Finsupp.single Δ 1 := by
  have hP : h ∉ P := fun hh => hhΔ (hPΔ hh)
  have hone : multAt (P ⊔ Ideal.span {g}) Δ = 1 := by
    unfold multAt
    rw [dif_pos hΔp, DiagonalOrderOne.length_eq_one_of_sat _ Δ
      (sup_le hPΔ ((Ideal.span_singleton_le_iff_mem _).2 hgΔ)) hsat]
    rfl
  have hJΔ : P ⊔ Ideal.span {g * h} ≤ Δ :=
    sup_le hPΔ ((Ideal.span_singleton_le_iff_mem _).mpr (Δ.mul_mem_right h hgΔ))
  have hΔ : Δ ∈ divSupp P (g * h) := by
    refine ⟨⟨⟨hΔp, hJΔ⟩, fun Q hQ hQΔ => ?_⟩, hrel⟩
    by_contra hΔQ
    have hPQ : P ≤ Q := le_sup_left.trans hQ.2
    obtain ⟨u, v, huQ, hvQ, hm⟩ :=
      key Q hQ.1 (fun k => (hrel k).imp fun _ hi hq' => hi (hQΔ hq')) hPQ hΔQ
    have hhQ : h ∉ Q := fun hh' => hhΔ (hQΔ hh')
    have hgQ : g ∈ Q :=
      (hQ.1.mem_or_mem (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).resolve_right hhQ
    have hvh : v * h ∈ Q := by
      have e : v * h = u * g - (u * g - v * h) := by ring
      rw [e]
      exact Q.sub_mem (Q.mul_mem_left u hgQ) (hPQ hm)
    rcases hQ.1.mem_or_mem hvh with h1 | h1
    exacts [hvQ h1, hhQ h1]
  ext W
  have hcg := DiagonalDivisor.divCycle_eq_ite (s := g) hP W
  have hch := DiagonalDivisor.divCycle_eq_ite (s := h) hgP W
  rw [mul_comm h g] at hch
  rw [Finsupp.add_apply, hcg, hch, Finsupp.single_apply]
  by_cases hW : W ∈ divSupp P (g * h)
  · rw [if_pos hW, if_pos hW]
    have hWp : W.IsPrime := hW.1.1.1
    by_cases hWΔ : Δ = W
    · rw [if_pos hWΔ, ← hWΔ, hone, DiagonalOrder.multAt_eq_zero_of_not_le hΔp
        (fun hle => hhΔ (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self h))))]
    · rw [if_neg hWΔ, add_zero]
      have hPW : P ≤ W := le_sup_left.trans hW.1.1.2
      have hΔW : ¬ Δ ≤ W := fun hle => hWΔ (le_antisymm hle (hW.1.2 ⟨hΔp, hJΔ⟩ hle))
      obtain ⟨u, v, hu, hv, hm⟩ := key W hWp hW.2 hPW hΔW
      exact DiagonalOrder.multAt_sup_span_eq hWp hPW hu hv hm
  · rw [if_neg hW, if_neg hW, if_neg (fun h' : Δ = W => hW (h' ▸ hΔ)), add_zero]
end PositivityTheory.Xgp.W
