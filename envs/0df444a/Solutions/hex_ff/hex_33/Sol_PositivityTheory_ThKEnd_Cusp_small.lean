-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.small
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:57.159905+00:00
-- url     : https://prove2.me/submissions/201884cc-e585-4ee4-a020-2eae729b6e9b

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_70.hex_3e.Thm_PositivityTheory_ThKEnd_Cusp_decomp
import Theorems.hex_dd.hex_35.Thm_PositivityTheory_ThKEnd_Cusp_near
import Theorems.hex_42.hex_ba.Thm_PositivityTheory_ThKEnd_Cusp_scl_open
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]
theorem solution {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {φ : V → ℂ}
    (hφ : φ ∈ SB V) (h : ∀ Y₀, φ Y₀ ≠ 0 → ∃ Ω ∈ 𝓝 Y₀, ∀ a : k, a ≠ 0 → ∀ x, (∀ v ∈ scl a Λ, x + v ∈ Ω) → l (cosI (scl a Λ) x) = 0) :
    l φ = 0 := by
  have hK : IsCompact {y | φ y ≠ 0} :=
    hφ.2.isCompact.of_isClosed_subset (hφ.1.isClopen_fiber 0).compl.1 subset_closure
  have h1 : ∀ᶠ a : k in 𝓝 0, ∀ x ∈ {y | φ y ≠ 0}, a ≠ 0 → (∀ v ∈ scl a Λ, φ (x + v) = φ x) ∧ l (cosI (scl a Λ) x) = 0 :=
    hK.eventually_forall_of_forall_eventually fun Y₀ hY => by
      obtain ⟨Ω, hΩ, hh⟩ := h Y₀ hY
      filter_upwards [near (k := k) hc hΩ, near (k := k) hc ((hφ.1.isOpen_fiber (φ Y₀)).mem_nhds rfl)] with z e1 e2 h0
      refine ⟨fun v hv => ?_, hh _ h0 _ (e1 h0)⟩
      have a1 : φ (z.2 + v) = φ Y₀ := e2 h0 v hv
      have a2 : φ (z.2 + 0) = φ Y₀ := e2 h0 0 (zero_mem _)
      rw [a1, ← a2, add_zero]
  obtain ⟨a, ha, ha0⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have ha0 : a ≠ 0 := ha0
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun c => {y | y - c ∈ scl a Λ}) fun c _ =>
    ((scl_open ho a).preimage (f := fun y => y - c) (by fun_prop)).mem_nhds (by simp)
  refine decomp l (scl a Λ) s φ (fun x v hv => ?_) (fun y hy => by simpa using hs hy) fun x hx => (ha x hx ha0).2
  by_cases hx : φ x = 0
  · by_contra e
    have := (ha (x + v) (fun e' => e (e'.trans hx.symm)) ha0).1 (-v) (neg_mem hv)
    rw [add_neg_cancel_right] at this
    exact e this.symm
  · exact (ha x hx ha0).1 v hv
