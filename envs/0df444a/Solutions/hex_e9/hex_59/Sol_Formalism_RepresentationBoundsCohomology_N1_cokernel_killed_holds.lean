-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.cokernel_killed_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:06:12.070958+00:00
-- url     : https://prove2.me/submissions/f78c47aa-3e35-4556-bbcc-fc3728ee9161

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : CokernelKilledByPower := by
  intro A _ D₁ D₂ _ _ _ _ f N₁ N₂ π l a hsurj hfN hl hdens hsat hfg
  classical
  have hsat' : ∀ (b : ℕ) (d : D₂), (∃ k : ℕ, π ^ k • (l ^ b • d) ∈ N₂) → ∃ k : ℕ, π ^ k • d ∈ N₂ := by
    intro b
    induction b with
    | zero => intro d h; simpa using h
    | succ b ih =>
      intro d ⟨k, hk⟩
      apply ih
      apply hsat
      exact ⟨k, by rwa [smul_smul l, ← pow_succ']⟩
  have hpt : ∀ n ∈ N₂, ∃ c : ℕ, ∃ n₁ ∈ N₁, f n₁ = π ^ c • n := by
    intro n hn
    obtain ⟨d, rfl⟩ := hsurj n
    obtain ⟨k, n₁, hn₁, d', hd⟩ := hdens d
    have h1 : l ^ a • f d' = π ^ k • f d - f n₁ := by
      rw [← map_smul, ← map_smul, hd, map_add]
      abel
    obtain ⟨j, hj⟩ := hsat' a (f d') ⟨0, by
      rw [pow_zero, one_smul, h1]
      exact N₂.sub_mem (N₂.smul_mem _ hn) (hfN _ hn₁)⟩
    obtain ⟨n₁', hn₁', hf'⟩ := hl _ hj
    refine ⟨j + k, π ^ j • n₁ + n₁', N₁.add_mem (N₁.smul_mem _ hn₁) hn₁', ?_⟩
    rw [map_add, map_smul, hf', pow_add, mul_smul, smul_comm (l ^ a), h1, smul_sub]
    abel
  have huni : ∀ s : Finset D₂, (∀ x ∈ s, x ∈ N₂) →
      ∃ c : ℕ, ∀ x ∈ s, ∃ n₁ ∈ N₁, f n₁ = π ^ c • x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert x s hx ih =>
      intro h
      obtain ⟨c, hc⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      obtain ⟨c', n', hn', hf'⟩ := hpt x (h x (Finset.mem_insert_self _ _))
      refine ⟨c + c', ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨π ^ c • n', N₁.smul_mem _ hn', by rw [map_smul, hf', pow_add, mul_smul]⟩
      · obtain ⟨n, hn, hf⟩ := hc y hy
        exact ⟨π ^ c' • n, N₁.smul_mem _ hn, by rw [map_smul, hf, pow_add, mul_comm, mul_smul]⟩
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨c, hc⟩ := huni s (fun x hx => hs ▸ Submodule.subset_span hx)
  refine ⟨c, fun n hn => ?_⟩
  have hle : Submodule.span A (s : Set D₂) ≤
      (N₁.map f).comap (π ^ c • (LinearMap.id : D₂ →ₗ[A] D₂)) := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨n₁, h1, h2⟩ := hc x hx
    exact ⟨n₁, h1, by simpa using h2⟩
  obtain ⟨n₁, h1, h2⟩ := hle (hs ▸ hn)
  exact ⟨n₁, h1, by simpa using h2⟩
end Formalism.RepresentationBoundsCohomology.N1
