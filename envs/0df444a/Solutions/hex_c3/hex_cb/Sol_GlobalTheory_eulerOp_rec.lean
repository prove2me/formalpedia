-- Prove2me | solution 1 for GlobalTheory.eulerOp_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:12:02.004671+00:00
-- url     : https://prove2.me/submissions/9fb9bc4f-46c7-4d17-9e34-db0ece960c16

import Mathlib
import Definitions.hex_90.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSumStatement
import Definitions.hex_01.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummableStatement
import Definitions.hex_ca.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (a : ∀ v, X v → ℂ) (s : ι → ℝ) (B : (∀ v, X v) → (H →L[ℂ] H)) (Z : ι → (H →L[ℂ] H)), (∀ v, a v (x0 v) = 1) → (∀ v (f : ∀ v, X v), {w | f w ≠ x0 w}.Finite → f v = x0 v → HasSum (fun x => a v x • B (Function.update f v x)) (B f * Z v)) → Summable (fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => (∏ᶠ u, a u (f.1 u)) • B f.1) → ∀ (S : Finset ι) (v : ι), v ∉ S → HasSum (fun f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ insert v S, f.1 w = x0 w} => (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) ((∑' f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ S, f.1 w = x0 w}, (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) * Z v) := by
  intro ι _ X x0 H _ _ _ a s B Z ha0 hZ hsum S v hv
  classical
  have hprod : ∀ (T : Finset ι) (f : ∀ v, X v), (∀ w ∉ T, f w = x0 w) →
      (∏ᶠ u, a u (f u)) = ∏ u ∈ T, a u (f u) := by
    intro T f hf
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    rw [Function.mem_mulSupport] at hw
    by_contra h
    exact hw (by rw [hf w h, ha0])
  have hfinU : ∀ (g : ∀ v, X v) (x : X v), {w | g w ≠ x0 w}.Finite →
      {w | Function.update g v x w ≠ x0 w}.Finite := by
    intro g x hg
    apply (hg.insert v).subset
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    · right; simpa [Function.update_of_ne h] using hw
  let e : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ S, f.1 w = x0 w} × X v →
      {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ insert v S, f.1 w = x0 w} :=
    fun p => ⟨⟨Function.update p.1.1.1 v p.2, hfinU _ _ p.1.1.2⟩, fun w hw => by
      have h1 : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self _ _)
      have h2 : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
      simp only [Function.update_of_ne h1]; exact p.1.2 w h2⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨g, x⟩ ⟨g', x'⟩ h
      have h' : Function.update g.1.1 v x = Function.update g'.1.1 v x' :=
        congrArg (fun f => f.1.1) h
      have hx : x = x' := by simpa using congrFun h' v
      subst hx
      have hg : g.1.1 = g'.1.1 := by
        funext w
        by_cases hw : w = v
        · rw [hw, g.2 v hv, g'.2 v hv]
        · simpa [Function.update_of_ne hw] using congrFun h' w
      exact Prod.ext (Subtype.ext (Subtype.ext hg)) rfl
    · intro f
      refine ⟨(⟨⟨Function.update f.1.1 v (x0 v), hfinU _ _ f.1.2⟩, fun w hw => ?_⟩, f.1.1 v), ?_⟩
      · show Function.update f.1.1 v (x0 v) w = x0 w
        by_cases h : w = v
        · rw [h]; simp
        · rw [Function.update_of_ne h]; exact f.2 w (by simp [h, hw])
      · apply Subtype.ext; apply Subtype.ext; simp [e]
  have hsumI : Summable (fun f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ insert v S, f.1 w = x0 w} =>
      (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) :=
    hsum.comp_injective (f := fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => (∏ᶠ u, a u (f.1 u)) • B f.1) Subtype.val_injective
  have hsumS : Summable (fun f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ S, f.1 w = x0 w} =>
      (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) :=
    hsum.comp_injective (f := fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => (∏ᶠ u, a u (f.1 u)) • B f.1) Subtype.val_injective
  have hall := (Equiv.ofBijective e he).hasSum_iff.mpr hsumI.hasSum
  have hfib : ∀ g : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ S, f.1 w = x0 w},
      HasSum (fun x => ((fun f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ insert v S, f.1 w = x0 w} =>
        (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) ∘ (Equiv.ofBijective e he)) (g, x))
        (((∏ᶠ u, a u (g.1.1 u)) • B g.1.1) * Z v) := by
    intro g
    have hgv : g.1.1 v = x0 v := g.2 v hv
    have key : ∀ x, ((fun f : {f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} // ∀ w ∉ insert v S, f.1 w = x0 w} =>
        (∏ᶠ u, a u (f.1.1 u)) • B f.1.1) ∘ (Equiv.ofBijective e he)) (g, x) =
        (∏ᶠ u, a u (g.1.1 u)) • (a v x • B (Function.update g.1.1 v x)) := by
      intro x
      simp only [Function.comp, Equiv.ofBijective_apply, e]
      rw [smul_smul, hprod (insert v S) _ ?_, hprod S _ g.2, Finset.prod_insert hv]
      · congr 1
        rw [Function.update_self, mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro w hw
        rw [Function.update_of_ne (by rintro rfl; exact hv hw)]
      · intro w hw
        have h1 : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self _ _)
        have h2 : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne h1]; exact g.2 w h2
    simp_rw [key]
    rw [smul_mul_assoc]
    exact (hZ v g.1.1 g.1.2 hgv).const_smul _
  have h3 := hall.prod_fiberwise hfib
  have h4 := hsumS.hasSum.mul_right (Z v)
  rw [← h3.unique h4]
  exact hsumI.hasSum
end GlobalTheory
