-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_proof_97d006bd705e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:14:57.814002+00:00
-- url     : https://prove2.me/submissions/b01c4bb8-73e2-46f0-a989-68d4b3c5a135

import Mathlib
import Definitions.hex_ac.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagDiv
import Definitions.hex_e6.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagOffUnit
import Definitions.hex_07.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagOrdOne
import Definitions.hex_7f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagRelevant
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Theorems.hex_dd.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_multAt_eq_zero_of_not_le_a33d6d2519c2
import Theorems.hex_1e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_multAt_sup_span_eq_96e87095134c
import Theorems.hex_8b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_wwIdeal_le_diag_0ae825592b27
import Theorems.hex_50.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_aeval_diag_eq_5d1249f546d0
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalOrder
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOrd
theorem _root_.solution (hU : DiagOffUnit.Statement) (hO : DiagOrdOne.Statement) (hR : DiagRelevant.Statement) :
    DiagOrd.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hS hG hD hx a ha n g h hg hh hP hq
  have hrel := hR Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha
  have hone := hO Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha n g h hg hh hP hq
  have hunit := hU Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha
  set P := T.wwIdeal x δ e φ (a 0) (a 1) with hPdef
  set Δ := T.wwIdeal x δ e φ (a 0) (a 0) with hΔdef
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  have hΔp : Δ.IsPrime := RingHom.ker_isPrime _
  have hPΔ : P ≤ Δ := wwIdeal_le_diag x δ e φ a ha
  have hhΔ : h ∉ Δ := by
    refine (DiagRAux.not_mem_ker_iff_aeval_ne _ h _ hh).2 ?_
    rw [aeval_diag_eq x δ e φ (a 0) (a 1) hh]
    exact (DiagRAux.not_mem_ker_iff_aeval_ne _ h _ hh).1 hP
  have hgΔ : g ∈ Δ := by
    by_contra hgn
    rw [multAt_eq_zero_of_not_le hΔp (fun hle => hgn (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))))]
      at hone
    exact zero_ne_one hone
  have hJΔ : P ⊔ Ideal.span {g * h} ≤ Δ :=
    sup_le hPΔ ((Ideal.span_singleton_le_iff_mem _).mpr (Δ.mul_mem_right h hgΔ))
  have key : ∀ W : Ideal (MRing (T.wwIdx ι ν κ)), W.IsPrime → IsRelevant W → P ≤ W → ¬ Δ ≤ W →
      ∃ u v, u ∉ W ∧ v ∉ W ∧ u * g - v * h ∈ P := by
    intro W hW hWr hPW hΔW
    obtain ⟨α, β, u, v, hu, hv, hdeg, huW, hvW, huv⟩ := hunit W hW hWr hPW hΔW
    refine ⟨u, v, huW, hvW, ?_⟩
    have hβ : β + T.wwDeg (n + 3) 0 = α + T.wwDeg n 1 := by
      funext k
      have := hdeg k
      cases k <;> simp only [T.wwDeg, Pi.add_apply] at this ⊢ <;> omega
    have hd : IsMultiHomog (u * g - v * h) (α + T.wwDeg n 1) :=
      exHomog_sub (exHomog_mul hu hg) (hβ ▸ exHomog_mul hv hh)
    by_contra hn
    apply (DiagRAux.not_mem_ker_iff_aeval_ne _ _ _ hd).1 hn
    rw [map_sub, map_mul, map_mul, hq, ← huv]
    ring
  refine ⟨⟨⟨⟨hΔp, hJΔ⟩, fun Q hQ hQΔ => ?_⟩, hrel⟩, fun W hW => ?_⟩
  · by_contra hΔQ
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
  · have hWp : W.IsPrime := hW.1.1.1
    by_cases hWΔ : W = Δ
    · rw [if_pos hWΔ, hWΔ, hone, multAt_eq_zero_of_not_le hΔp
        (fun hle => hhΔ (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self h))))]
      norm_num
    · rw [if_neg hWΔ]
      have hPW : P ≤ W := le_sup_left.trans hW.1.1.2
      have hΔW : ¬ Δ ≤ W := fun hle => hWΔ (le_antisymm (hW.1.2 ⟨hΔp, hJΔ⟩ hle) hle)
      obtain ⟨u, v, hu, hv, hm⟩ := key W hWp hW.2 hPW hΔW
      rw [multAt_sup_span_eq hWp hPW hu hv hm]
      simp
end DiagOrd
end GroundTheory.Heights₂.Heights.Inter
