-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_determining_set
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:23:49.941911+00:00
-- url     : https://prove2.me/submissions/86b87b7b-9281-46b1-8735-71031a5c9606

import Mathlib
import Definitions.hex_0c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSet
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_12.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {A : Type} (W : Submodule ℂ (A → ℂ)), FiniteDimensional ℂ W → ∃ S : Finset A, ∀ w ∈ W, (∀ a ∈ S, w a = 0) → w = 0 := by
  intro A W hW
  classical
  let K : Finset A → Submodule ℂ W := fun S => ⨅ a ∈ S, LinearMap.ker ((LinearMap.proj a : (A → ℂ) →ₗ[ℂ] ℂ).comp W.subtype)
  have hK : ∀ S w, w ∈ K S ↔ ∀ a ∈ S, (w : A → ℂ) a = 0 := by
    intro S w; simp [K, Submodule.mem_iInf]
  obtain ⟨S, hS⟩ : ∃ S : Finset A, ∀ T : Finset A, Module.finrank ℂ (K S) ≤ Module.finrank ℂ (K T) := by
    obtain ⟨S, -, hS⟩ := (measure (fun S : Finset A => Module.finrank ℂ (K S))).wf.has_min Set.univ ⟨∅, trivial⟩
    exact ⟨S, fun T => not_lt.1 (hS T trivial)⟩
  refine ⟨S, fun w hw hS0 => ?_⟩
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hle : K (insert a S) ≤ K S := by
    intro x hx; rw [hK] at hx ⊢; intro b hb; exact hx b (Finset.mem_insert_of_mem hb)
  have hlt : K (insert a S) < K S := by
    refine lt_of_le_of_ne hle (fun h => ?_)
    have hm : (⟨w, hw⟩ : W) ∈ K S := (hK _ _).2 hS0
    rw [← h, hK] at hm
    exact ha (hm a (Finset.mem_insert_self _ _))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  exact absurd (hS (insert a S)) (not_le.2 this)
