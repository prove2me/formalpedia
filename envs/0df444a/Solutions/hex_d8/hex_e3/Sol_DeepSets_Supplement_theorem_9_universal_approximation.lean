-- Prove2me | solution 1 for DeepSets.Supplement.theorem_9_universal_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:31:03.648287+00:00
-- url     : https://prove2.me/submissions/8c3e6483-af80-4542-bef5-08fe55004730

import Definitions.hex_50.hex_16.Def_DeepSets_Supplement_IsPermInvariantOn
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
set_option maxHeartbeats 1200000



open DeepSets.Supplement
open MvPolynomial

private theorem p2m_extended_exists_delta_polynomial (d : ℕ) (S : Finset (Fin d → ℝ))
    (v : Fin d → ℝ) :
    ∃ p : MvPolynomial (Fin d) ℝ,
      eval v p = 1 ∧ ∀ w ∈ S, w ≠ v → eval w p = 0 := by
  classical
  have hsep (w : ↥(S.erase v)) : ∃ j : Fin d, v j ≠ w.1 j := by
    by_contra! h
    exact (Finset.mem_erase.mp w.2).1 (funext fun i => (h i).symm)
  let i : ↥(S.erase v) → Fin d := fun w => Classical.choose (hsep w)
  let q : ↥(S.erase v) → MvPolynomial (Fin d) ℝ := fun w =>
    C ((v (i w) - w.1 (i w))⁻¹) * (X (i w) - C (w.1 (i w)))
  refine ⟨∏ w, q w, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro w _
    simp only [q, map_mul, eval_C, map_sub, eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (Classical.choose_spec (hsep w)))
  · intro w hw hwv
    let t : ↥(S.erase v) := ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [q, t]

private theorem p2m_extended_equiv_of_polynomial_pools_eq {d M : ℕ}
    (x y : Fin M → Fin d → ℝ)
    (h : ∀ p : MvPolynomial (Fin d) ℝ, ∑ m, eval (x m) p = ∑ m, eval (y m) p) :
    ∃ π : Equiv.Perm (Fin M), y ∘ π = x := by
  classical
  have hcard (v : Fin d → ℝ) :
      Fintype.card {m : Fin M // x m = v} = Fintype.card {m : Fin M // y m = v} := by
    let S : Finset (Fin d → ℝ) := Finset.univ.image x ∪ Finset.univ.image y
    obtain ⟨p, hpv, hp⟩ := p2m_extended_exists_delta_polynomial d S v
    have hx (m : Fin M) : eval (x m) p = if x m = v then (1 : ℝ) else 0 := by
      split_ifs with he
      · simpa only [he] using hpv
      · exact hp (x m) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)) he
    have hy (m : Fin M) : eval (y m) p = if y m = v then (1 : ℝ) else 0 := by
      split_ifs with he
      · simpa only [he] using hpv
      · exact hp (y m) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)) he
    have heq := h p
    simp only [hx, hy, Finset.sum_boole] at heq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast heq
  let e : ∀ v : Fin d → ℝ, {m : Fin M // x m = v} ≃ {m : Fin M // y m = v} :=
    fun v => Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩



/-!
A continuous function on a compact space descends continuously along the
range restriction of a continuous map to a product of real lines, whenever
it is constant on the fibers of that map.
-/

private theorem p2m_extended_continuous_factor_on_range
    {X σ : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → (σ → ℝ)) (hF : Continuous F)
    (f : X → ℝ) (hf : Continuous f)
    (hfib : ∀ x y, F x = F y → f x = f y) :
    ∃ g : ↥(Set.range F) → ℝ, Continuous g ∧
      ∀ x, g ⟨F x, Set.mem_range_self x⟩ = f x := by
  classical
  let g : Set.range F → ℝ := fun z => f (Classical.choose z.property)
  have hg : ∀ x, g ⟨F x, Set.mem_range_self x⟩ = f x := by
    intro x
    exact hfib _ x (Classical.choose_spec (Set.mem_range_self x))
  have hq : Topology.IsQuotientMap (Set.rangeFactorization F) :=
    Topology.IsQuotientMap.of_surjective_continuous
      Set.rangeFactorization_surjective hF.rangeFactorization
  refine ⟨g, hq.continuous_iff.mpr ?_, hg⟩
  have hcomp : g ∘ Set.rangeFactorization F = f := funext hg
  rw [hcomp]
  exact hf



universe u

/-- A continuous real function on a compact subset of a product of real lines is
uniformly approximated by a polynomial in finitely many coordinates. -/
private theorem p2m_extended_finite_polynomial_approx {σ : Type u} (Z : Set (σ → ℝ))
    (hZ : IsCompact Z) (g : Z → ℝ) (hg : Continuous g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (φ : Fin L → σ) (ρ : MvPolynomial (Fin L) ℝ),
      ∀ z : Z, |g z - MvPolynomial.eval (fun l => z.1 (φ l)) ρ| < ε := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let coord : σ → C(Z, ℝ) := fun s =>
    ⟨fun z => z.1 s, (continuous_apply s).comp continuous_subtype_val⟩
  let peval : MvPolynomial σ ℝ →ₐ[ℝ] C(Z, ℝ) := MvPolynomial.aeval coord
  have hsep : peval.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨s, hs⟩ : ∃ s, x.1 s ≠ y.1 s := by
      by_contra h
      apply hxy
      apply Subtype.ext
      funext s
      by_contra hs
      exact h ⟨s, hs⟩
    refine ⟨(coord s : Z → ℝ), ?_, hs⟩
    refine ⟨coord s, ?_, rfl⟩
    exact ⟨MvPolynomial.X s, by simp [peval]⟩
  obtain ⟨q, hq⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      peval.range hsep g hg ε hε
  obtain ⟨p, hp⟩ := q.property
  change peval p = q.val at hp
  obtain ⟨L, φ, _hφ, ρ, hρ⟩ := MvPolynomial.exists_fin_rename p
  refine ⟨L, φ, ρ, ?_⟩
  intro z
  have heval : (peval p) z = MvPolynomial.eval z.1 p := by
    simpa [peval, coord] using
      MvPolynomial.comp_aeval_apply coord (ContinuousMap.evalAlgHom ℝ ℝ z) p
  have happ := hq z
  change ‖(q.val : C(Z, ℝ)) z - g z‖ < ε at happ
  rw [← hp, heval, hρ, MvPolynomial.eval_rename] at happ
  simpa only [Real.norm_eq_abs, abs_sub_comm, Function.comp_def] using happ

open DeepSets.Supplement

theorem solution (d M : ℕ) (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (f : (Fin M → Fin d → ℝ) → ℝ)
    (hf_cont : ContinuousOn f (Set.univ.pi fun _ : Fin M => K))
    (hf_inv : IsPermInvariantOn K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (φ : Fin L → MvPolynomial (Fin d) ℝ) (ρ : MvPolynomial (Fin L) ℝ),
      ∀ x ∈ Set.univ.pi (fun _ : Fin M => K),
        |f x - MvPolynomial.eval (∑ m, fun l => MvPolynomial.eval (x m) (φ l)) ρ| < ε := by
  classical
  let X := ↥(Set.univ.pi (fun _ : Fin M => K))
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin M => K)) :=
    isCompact_univ_pi (fun _ => hK)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hcomp
  let F : X → (MvPolynomial (Fin d) ℝ → ℝ) :=
    fun x p => ∑ m, MvPolynomial.eval (x.1 m) p
  have hF : Continuous F := by
    apply continuous_pi
    intro p
    apply continuous_finset_sum
    intro m _
    exact (MvPolynomial.continuous_eval p).comp
      ((continuous_apply m).comp continuous_subtype_val)
  have hf : Continuous (fun x : X => f x.1) :=
    continuousOn_iff_continuous_restrict.mp hf_cont
  have hfib : ∀ x y : X, F x = F y → f x.1 = f y.1 := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := p2m_extended_equiv_of_polynomial_pools_eq x.1 y.1 (fun p => congrFun hxy p)
    have hy : ∀ m, y.1 m ∈ K := fun m => y.2 m (Set.mem_univ m)
    have h := hf_inv y.1 hy π
    rw [hπ] at h
    exact h
  obtain ⟨g, hg, hgf⟩ := p2m_extended_continuous_factor_on_range F hF (fun x : X => f x.1) hf hfib
  obtain ⟨L, φ, ρ, happ⟩ := p2m_extended_finite_polynomial_approx (Set.range F) (isCompact_range hF) g hg ε hε
  refine ⟨L, φ, ρ, ?_⟩
  intro x hx
  let x' : X := ⟨x, hx⟩
  have h := happ ⟨F x', Set.mem_range_self x'⟩
  rw [hgf x'] at h
  have hpool : (∑ m, fun l => MvPolynomial.eval (x m) (φ l)) =
      (fun l => ∑ m, MvPolynomial.eval (x m) (φ l)) := by
    funext l
    simp only [Finset.sum_apply]
  rw [hpool]
  exact h

