-- Prove2me | solution 1 for WeakCosmicCensorship.pd_metric_eq_christoffel
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T09:19:04.933016+00:00
-- url     : https://prove2.me/submissions/84c96226-b792-4a21-b308-932cf8863118

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- Metric compatibility of the four-dimensional chart connection: the derivative of a component
of `g` is the Christoffel symbol contracted with `g`. -/
theorem solution (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hsymm : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  have hginv : ∀ d e : Fin 4, ginv g x d e = ginv g x e d := by
    intro d e
    have hT : Matrix.transpose (g x) = g x := by
      ext u v
      exact hsymm v u
    calc ginv g x d e = ((g x)⁻¹) d e := rfl
      _ = (Matrix.transpose (g x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((g x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((g x)⁻¹) e d := rfl
      _ = ginv g x e d := rfl
  have hmul : ∀ d c : Fin 4, ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (g x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hmul' : ∀ d c : Fin 4, ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
    intro d c
    rw [← hmul d c]
    exact Finset.sum_congr rfl fun e _ => by rw [hginv e d]
  have hchr : ∀ p q r : Fin 4, ∑ e : Fin 4, christoffel g e p q x * g x e r
      = (1 / 2 : ℝ) * (pd p (fun z => g z r q) x + pd q (fun z => g z p r) x
          - pd r (fun z => g z p q) x) := by
    intro p q r
    calc ∑ e : Fin 4, christoffel g e p q x * g x e r
        = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
            (pd p (fun z => g z d q) x + pd q (fun z => g z p d) x
              - pd d (fun z => g z p q) x)) * g x e r := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [christoffel, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e r *
            (pd p (fun z => g z d q) x + pd q (fun z => g z p d) x
              - pd d (fun z => g z p q) x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e r) *
            (pd p (fun z => g z d q) x + pd q (fun z => g z p d) x
              - pd d (fun z => g z p q) x) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_mul]
      _ = (1 / 2 : ℝ) * (pd p (fun z => g z r q) x + pd q (fun z => g z p r) x
            - pd r (fun z => g z p q) x) := by
          simp only [hmul']
          simp
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [hchr a b c, h2, hchr a c b, hbc]
  ring
