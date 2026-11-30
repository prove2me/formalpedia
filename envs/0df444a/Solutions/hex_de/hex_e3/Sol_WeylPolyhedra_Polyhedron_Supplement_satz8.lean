-- Prove2me | solution 1 for WeylPolyhedra.Polyhedron.Supplement.satz8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:28.084683+00:00
-- url     : https://prove2.me/submissions/dcb92814-5dea-4a3a-9422-e871f38ed97c

import Mathlib
import Definitions.hex_3c.hex_c5.Def_WeylPolyhedra_Shared_NonDegenerate
import Definitions.hex_c6.hex_fe.Def_WeylPolyhedra_Polyhedron_Duality

open WeylPolyhedra
open WeylPolyhedra.Polyhedron

/-- Weyl (1935), §3 II, p. 298, Satz 8: let `S ⊆ ℝⁿ` be a finite non-degenerate system of
inequalities (the standing hypothesis of Satz 4–8) and `π ∈ (S)`. Then `π` is an extreme
solution of `S` if and only if every decomposition `π = ξ′ + ξ″ + ⋯` into finitely many
summands of `(S)` is the trivial one: `ξ^(i) = ρ_i π` with `ρ_i ≥ 0` and `∑ ρ_i = 1`. -/
theorem solution {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : Shared.NonDegenerate S) (π : Fin n → ℝ)
    (hπ : π ∈ solutionRegion S) :
    IsExtremeSolution S π ↔
      ∀ (k : ℕ) (ξ : Fin k → Fin n → ℝ), (∀ i, ξ i ∈ solutionRegion S) → ∑ i, ξ i = π →
        ∃ ρ : Fin k → ℝ, (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = 1 ∧ ∀ i, ξ i = ρ i • π := by
          classical
          constructor
          · rintro ⟨-, hne, T, hTS, hcard, hli, hT0⟩ k ξ hξ hsum
            have hn : 0 < n := by
              rcases Nat.eq_zero_or_pos n with h | h
              · subst h
                exact absurd (Subsingleton.elim π 0) hne
              · exact h
            let M : Matrix T (Fin n) ℝ := Matrix.of (fun t : T => (t : Fin n → ℝ))
            have hrank : M.rank = n - 1 := by
              have h1 : M.rank = Fintype.card T := LinearIndependent.rank_matrix (M := M) hli
              rw [h1, Fintype.card_coe, hcard]
            have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
              have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
              have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = n - 1 := hrank
              rw [h2, Module.finrank_fin_fun] at h1
              omega
            have hmem : ∀ v : Fin n → ℝ, (∀ a ∈ T, a ⬝ᵥ v = 0) → v ∈ LinearMap.ker M.mulVecLin := by
              intro v hv
              rw [LinearMap.mem_ker]
              funext t
              exact hv t.1 t.2
            have hξ0 : ∀ i, ∀ a ∈ T, a ⬝ᵥ ξ i = 0 := by
              intro i a ha
              have h1 : ∑ j, a ⬝ᵥ ξ j = 0 := by
                rw [← dotProduct_sum, hsum]
                exact hT0 a ha
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hξ j a (hTS ha))).1 h1 i
                (Finset.mem_univ i)
            have hex : ∀ i, ∃ c : ℝ, ξ i = c • π := by
              intro i
              have hne' : (⟨π, hmem π hT0⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := by
                intro h
                exact hne (congrArg Subtype.val h)
              obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne').1 hker ⟨ξ i, hmem _ (hξ0 i)⟩
              exact ⟨c, (congrArg Subtype.val hc).symm⟩
            choose ρ hρ using hex
            refine ⟨ρ, ?_, ?_, hρ⟩
            · intro i
              have : ∃ a ∈ S, a ⬝ᵥ π ≠ 0 := by
                by_contra hcon
                push Not at hcon
                refine hne (hS π fun s hs => ?_)
                rw [dotProduct_comm]
                exact hcon s hs
              obtain ⟨a, ha, hane⟩ := this
              have hpos : 0 < a ⬝ᵥ π := lt_of_le_of_ne (hπ a ha) (Ne.symm hane)
              have h1 := hξ i a ha
              rw [hρ i, dotProduct_smul, smul_eq_mul] at h1
              exact nonneg_of_mul_nonneg_left h1 hpos
            · have h1 : (∑ i, ρ i) • π = (1 : ℝ) • π := by
                rw [Finset.sum_smul, one_smul]
                rw [← hsum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hsum]
                exact (hρ i).symm
              exact smul_left_injective ℝ hne h1
          · intro H
            have hne : π ≠ 0 := by
              intro h
              obtain ⟨ρ, -, h1, -⟩ := H 0 (fun i => i.elim0) (fun i => i.elim0) (by simp [h])
              simp at h1
            refine ⟨hπ, hne, ?_⟩
            let A : Finset (Fin n → ℝ) := S.filter (fun a => a ⬝ᵥ π = 0)
            have hspan : ∀ η : Fin n → ℝ, (∀ a ∈ A, a ⬝ᵥ η = 0) → ∃ c : ℝ, c • π = η := by
              intro η hη
              have key : ∀ a ∈ S, ∀ᶠ t : ℝ in nhds 0, 0 ≤ a ⬝ᵥ π + t * (a ⬝ᵥ η) ∧
                  0 ≤ a ⬝ᵥ π - t * (a ⬝ᵥ η) := by
                intro a ha
                by_cases h0 : a ⬝ᵥ π = 0
                · have h1 := hη a (Finset.mem_filter.2 ⟨ha, h0⟩)
                  simp [h0, h1]
                · have hpos : 0 < a ⬝ᵥ π := lt_of_le_of_ne (hπ a ha) (Ne.symm h0)
                  have c1 : Continuous fun t : ℝ => a ⬝ᵥ π + t * (a ⬝ᵥ η) := by fun_prop
                  have c2 : Continuous fun t : ℝ => a ⬝ᵥ π - t * (a ⬝ᵥ η) := by fun_prop
                  have e1 : ∀ᶠ t : ℝ in nhds 0, 0 < a ⬝ᵥ π + t * (a ⬝ᵥ η) :=
                    (c1.tendsto 0).eventually (lt_mem_nhds (by simpa using hpos))
                  have e2 : ∀ᶠ t : ℝ in nhds 0, 0 < a ⬝ᵥ π - t * (a ⬝ᵥ η) :=
                    (c2.tendsto 0).eventually (lt_mem_nhds (by simpa using hpos))
                  filter_upwards [e1, e2] with t h1 h2
                  exact ⟨h1.le, h2.le⟩
              have key2 : ∀ᶠ t : ℝ in nhds 0, ∀ a ∈ S, 0 ≤ a ⬝ᵥ π + t * (a ⬝ᵥ η) ∧
                  0 ≤ a ⬝ᵥ π - t * (a ⬝ᵥ η) := (Filter.eventually_all_finset S).2 key
              have key3 := (key2.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and
                self_mem_nhdsWithin
              obtain ⟨t, ht, ht0⟩ := key3.exists
              have ht0 : 0 < t := ht0
              obtain ⟨ρ, -, -, h3⟩ := H 2 ![(1/2 : ℝ) • (π + t • η), (1/2 : ℝ) • (π - t • η)]
                (by
                  intro i a ha
                  have := ht a ha
                  fin_cases i
                  · simp only [Fin.zero_eta, Matrix.cons_val_zero, dotProduct_smul, dotProduct_add,
                      smul_eq_mul]
                    linarith [this.1]
                  · simp only [Fin.mk_one, Matrix.cons_val_one, dotProduct_smul, dotProduct_sub,
                      smul_eq_mul, Matrix.cons_val_fin_one]
                    linarith [this.2])
                (by
                  rw [Fin.sum_univ_two]
                  funext j
                  simp
                  ring)
              have h4 := h3 0
              simp only [Matrix.cons_val_zero] at h4
              refine ⟨(2 * ρ 0 - 1) / t, ?_⟩
              funext j
              have h5 := congrFun h4 j
              simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h5 ⊢
              field_simp
              linarith
            let M : Matrix A (Fin n) ℝ := Matrix.of (fun t : A => (t : Fin n → ℝ))
            have hπker : π ∈ LinearMap.ker M.mulVecLin := by
              rw [LinearMap.mem_ker]
              funext t
              exact (Finset.mem_filter.1 t.2).2
            have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
              have hne' : (⟨π, hπker⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := by
                intro h
                exact hne (congrArg Subtype.val h)
              refine (finrank_eq_one_iff_of_nonzero' _ hne').2 ?_
              rintro ⟨w, hw⟩
              obtain ⟨c, hc⟩ := hspan w (fun a ha => by
                rw [LinearMap.mem_ker] at hw
                exact congrFun hw ⟨a, ha⟩)
              exact ⟨c, Subtype.ext hc⟩
            have hrank : M.rank = n - 1 := by
              have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
              have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := rfl
              rw [h2, hker, Module.finrank_fin_fun] at h1
              omega
            have hrow : Module.finrank ℝ (Submodule.span ℝ (A : Set (Fin n → ℝ))) = n - 1 := by
              rw [← hrank, Matrix.rank_eq_finrank_span_row]
              have : Set.range M.row = (A : Set (Fin n → ℝ)) := by
                ext v
                constructor
                · rintro ⟨t, rfl⟩
                  exact t.2
                · intro hv
                  exact ⟨⟨v, hv⟩, rfl⟩
              rw [this]
            obtain ⟨b, hbA, hbspan, hbli⟩ := exists_linearIndependent ℝ (A : Set (Fin n → ℝ))
            have hbfin : b.Finite := A.finite_toSet.subset hbA
            obtain ⟨T, rfl⟩ := hbfin.exists_finset_coe
            refine ⟨T, ?_, ?_, hbli, ?_⟩
            · intro a ha
              exact (Finset.mem_filter.1 (hbA ha)).1
            · rw [← hrow, ← hbspan]
              exact (finrank_span_finset_eq_card hbli).symm
            · intro a ha
              exact (Finset.mem_filter.1 (hbA ha)).2
