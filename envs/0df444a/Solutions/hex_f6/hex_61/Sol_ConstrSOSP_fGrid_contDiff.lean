-- Prove2me | solution 1 for ConstrSOSP.fGrid_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T10:57:34.250463+00:00
-- url     : https://prove2.me/submissions/b522d3a8-7613-4613-8000-59d50d9470ea

import Mathlib
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid

import Definitions.hex_14.hex_7a.Def_ConstrSOSP_cellInterp

namespace GridEdge
open ConstrSOSP
private abbrev E := Fin 2 → ℝ

noncomputable def patch (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) : ℝ :=
  fsigma (-1 / 2) (fun i j => val (a + (i : ℕ)) (b + (j : ℕ)))
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 0)
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 1) (p 0 - a) (p 1 - b)

theorem patch_smooth (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (a b : ℤ) :
    ContDiff ℝ 2 (patch val grad a b) := by
  unfold patch fsigma
  simp only [Fin.sum_univ_two, if_true, Fin.isValue, one_ne_zero, if_false]
  fun_prop

private def match₂ (f g : E → ℝ) (p : E) : Prop :=
  f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
    fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p

private theorem smooth_der {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private theorem vanish {f n r : E → ℝ} (hf : ContDiff ℝ 2 f) (hn : ContDiff ℝ 2 n)
    (hr : ContDiff ℝ 2 r) (p : E) (hp : n p = 0) :
    match₂ (fun t => f t + n t ^ 3 * r t) f p := by
  let A := fun t => n t * n t
  let B := fun t => n t * r t
  have hA : ContDiff ℝ 2 A := hn.mul hn
  have hB : ContDiff ℝ 2 B := hn.mul hr
  have da := hA.differentiable (by norm_num)
  have db := hB.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have ha : A p = 0 := by simp [A, hp]
  have hb : B p = 0 := by simp [B, hp]
  have had : fderiv ℝ A p = 0 := by
    have dn := hn.differentiable (by norm_num) p
    simp [A, fderiv_fun_mul dn dn, hp]
  have eqf : (fun t => f t + n t ^ 3 * r t) = fun t => f t + A t * B t := by
    funext t
    dsimp [A, B]
    ring
  rw [eqf]
  have eqd : fderiv ℝ (fun t => f t + A t * B t) = fun t =>
      fderiv ℝ f t + (A t • fderiv ℝ B t + B t • fderiv ℝ A t) := by
    funext t
    change fderiv ℝ (f + A * B) t = _
    rw [fderiv_add (df t) ((da t).mul (db t)), fderiv_mul (da t) (db t)]
  unfold match₂
  rw [eqd]
  refine ⟨by simp [ha], by simp [ha, hb], ?_⟩
  have dA := smooth_der hA
  have dB := smooth_der hB
  change fderiv ℝ (fderiv ℝ f + (A • fderiv ℝ B + B • fderiv ℝ A)) p = _
  rw [fderiv_add (smooth_der hf p) (((da p).smul (dB p)).add ((db p).smul (dA p))),
    fderiv_add ((da p).smul (dB p)) ((db p).smul (dA p)),
    fderiv_smul (da p) (dB p), fderiv_smul (db p) (dA p)]
  simp [ha, hb, had]

private noncomputable def tailH (u v g h s x : ℝ) : ℝ :=
  10*(v-u)-6*g-4*h-s + x*(-15*(v-u)+8*g+7*h+s/2) + x^2*(6*(v-u)-3*g-3*h)

private noncomputable def H (u v g h s x : ℝ) : ℝ :=
  u + g*x + s/2*x^2 + x^3*tailH u v g h s x

private theorem reverseH (u v g h s x : ℝ) :
    H u v g h s (x+1) = H v u (-h) (-g) s (-x) := by
  unfold H tailH
  ring

private theorem hermiteGlue (u v w g h k n : E → ℝ) (s : ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (hn : ContDiff ℝ 2 n) (p : E) (hp : n p = 0) :
    match₂ (fun t => H (u t) (v t) (g t) (h t) s (n t+1))
      (fun t => H (v t) (w t) (h t) (k t) s (n t)) p := by
  let f := fun t => v t + h t*n t + s/2*n t^2
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  let l := fun t => -tailH (v t) (u t) (-h t) (-g t) s (-n t)
  let r := fun t => tailH (v t) (w t) (h t) (k t) s (n t)
  have hl : ContDiff ℝ 2 l := by dsimp [l, tailH]; fun_prop
  have hr : ContDiff ℝ 2 r := by dsimp [r, tailH]; fun_prop
  have left : (fun t => H (u t) (v t) (g t) (h t) s (n t+1)) =
      fun t => f t + n t^3*l t := by
    funext t
    rw [reverseH]
    dsimp [H, f, l]
    ring
  rw [left]
  obtain ⟨a,b,c⟩ := vanish hf hn hl p hp
  obtain ⟨d,e,q⟩ := vanish hf hn hr p hp
  exact ⟨a.trans d.symm, b.trans e.symm, c.trans q.symm⟩

private noncomputable def basis (t : ℝ) := 6*t^5-15*t^4+10*t^3
private noncomputable def wl (t : ℝ) := t-6*t^3+8*t^4-3*t^5
private noncomputable def wr (t : ℝ) := -4*t^3+7*t^4-3*t^5
private noncomputable def quad (t : ℝ) := t^2*(1-t)^2

private theorem foldBasis (t : ℝ) : 6*t^5-15*t^4+10*t^3 = basis t := rfl
private theorem foldWl (t : ℝ) : t-6*t^3+8*t^4-3*t^5 = wl t := rfl
private theorem foldWr (t : ℝ) : -4*t^3+7*t^4-3*t^5 = wr t := rfl
private theorem foldQuad (t : ℝ) : t^2*(1-t)^2 = quad t := rfl

private theorem Hform (u v g h s x : ℝ) : H u v g h s x =
    u*(1-basis x)+v*basis x+g*wl x+h*wr x+s/2*quad x := by
  unfold H tailH basis wl wr quad
  ring

private theorem verticalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 0 1) (η 0 0) (η 0 1) s y)
      (H (z 1 0) (z 1 1) (η 1 0) (η 1 1) s y)
      (H (ξ 0 0) (ξ 0 1) 0 0 0 y)
      (H (ξ 1 0) (ξ 1 1) 0 0 0 y) s x := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem horizontalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 1 0) (ξ 0 0) (ξ 1 0) s x)
      (H (z 0 1) (z 1 1) (ξ 0 1) (ξ 1 1) s x)
      (H (η 0 0) (η 1 0) 0 0 0 x)
      (H (η 0 1) (η 1 1) 0 0 0 x) s y := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem Hsmooth (u v g h s : ℝ) (t : E → ℝ) (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 2 (fun p => H u v g h s (t p)) := by
  unfold H tailH
  fun_prop

theorem vertical (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 0 = ((a+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad (a+1) b) p := by
  let t := fun q : E => q 1 - (b : ℝ)
  let n := fun q : E => q 0 - ((a+1 : ℤ) : ℝ)
  let V := fun (i : ℤ) (q : E) =>
    H (val i b) (val i (b+1)) (grad i b 1) (grad i (b+1) 1) (-1/2) (t q)
  let G := fun (i : ℤ) (q : E) =>
    H (grad i b 0) (grad i (b+1) 0) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (i : ℤ) : patch val grad i b = fun q =>
      H (V i q) (V (i+1) q) (G i q) (G (i+1) q) (-1/2) (q 0 - i) := by
    funext q
    unfold patch
    rw [verticalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 0 - (a : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

theorem horizontal (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 1 = ((b+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad a (b+1)) p := by
  let t := fun q : E => q 0 - (a : ℝ)
  let n := fun q : E => q 1 - ((b+1 : ℤ) : ℝ)
  let V := fun (j : ℤ) (q : E) =>
    H (val a j) (val (a+1) j) (grad a j 0) (grad (a+1) j 0) (-1/2) (t q)
  let G := fun (j : ℤ) (q : E) =>
    H (grad a j 1) (grad (a+1) j 1) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (j : ℤ) : patch val grad a j = fun q =>
      H (V j q) (V (j+1) q) (G j q) (G (j+1) q) (-1/2) (q 1 - j) := by
    funext q
    unfold patch
    rw [horizontalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 1 - (b : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

end GridEdge

open Filter Topology

namespace ConstrSOSP

private noncomputable def gridCellIdx (lo hi : ℤ) (x : ℝ) : ℤ :=
  max lo (min (hi - 1) ⌊x⌋)

private theorem gridCellIdx_eventually (lo hi : ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, gridCellIdx lo hi y = gridCellIdx lo hi x ∨
      (gridCellIdx lo hi y + 1 = gridCellIdx lo hi x ∧
        x = (gridCellIdx lo hi x : ℝ)) := by
  have hupper := gt_mem_nhds (Int.lt_floor_add_one x)
  rcases (Int.floor_le x).eq_or_lt with heq | hlt
  · have hbelow : (⌊x⌋ : ℝ) - 1 < x := by linarith
    filter_upwards [lt_mem_nhds hbelow, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ - 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy₁.le)
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    unfold gridCellIdx
    by_cases h : max lo (min (hi - 1) ⌊y⌋) = max lo (min (hi - 1) ⌊x⌋)
    · exact Or.inl h
    · have hx : max lo (min (hi - 1) ⌊x⌋) = ⌊x⌋ := by omega
      exact Or.inr ⟨by omega, by rw [hx]; exact heq.symm⟩
  · filter_upwards [lt_mem_nhds hlt, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ ≤ ⌊y⌋ := Int.le_floor.mpr hy₁.le
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    exact Or.inl (by simp [gridCellIdx, h₂.antisymm h₁])

private theorem gridCellIdx_eventually_plane (lo hi : ℤ) (p : Fin 2 → ℝ) :
    ∀ᶠ z in 𝓝 p, ∀ i, gridCellIdx lo hi (z i) = gridCellIdx lo hi (p i) ∨
      (gridCellIdx lo hi (z i) + 1 = gridCellIdx lo hi (p i) ∧
        p i = (gridCellIdx lo hi (p i) : ℝ)) := by
  apply Filter.eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt (gridCellIdx_eventually lo hi (p i))

end ConstrSOSP

namespace ConstrSOSP
open Filter
open scoped Topology

section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem grid_hasFDerivAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (D : E →L[ℝ] F) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hd : ∀ i ∈ I, HasFDerivAt (patch i) D x) :
    HasFDerivAt (fun y => patch (tag y) y) D x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I,
      ‖patch i y - patch i x - D (y - x)‖ ≤ c * ‖y - x‖ :=
    (eventually_all_finset I).2 fun i hi => Asymptotics.isLittleO_iff.mp (hd i hi).isLittleO hc
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem grid_continuousAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hcont : ∀ i ∈ I, ContinuousAt (patch i) x) :
    ContinuousAt (fun y => patch (tag y) y) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, dist (patch i y) (patch i x) < ε :=
    (eventually_all_finset I).2 fun i hi => Metric.tendsto_nhds.mp (hcont i hi) ε hε
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

theorem grid_contDiff_two_of_pieces (tag : E → ι) (patch : ι → E → F)
    (hs : ∀ i, ContDiff ℝ 2 (patch i))
    (hglue : ∀ x, ∃ I : Finset ι, (∀ᶠ y in 𝓝 x, tag y ∈ I) ∧ ∀ i ∈ I,
      patch i x = patch (tag x) x ∧
      fderiv ℝ (patch i) x = fderiv ℝ (patch (tag x)) x ∧
      fderiv ℝ (fderiv ℝ (patch i)) x = fderiv ℝ (fderiv ℝ (patch (tag x))) x) :
    ContDiff ℝ 2 (fun x => patch (tag x) x) := by
  let D := fun i => fderiv ℝ (patch i)
  let H := fun i => fderiv ℝ (D i)
  have hs' (i : ι) : ContDiff ℝ 1 (D i) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (hs i) |>.2.2
  have hf (x : E) : HasFDerivAt (fun y => patch (tag y) y) (D (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag patch x I _ hloc (fun i hi => (ha i hi).1) ?_
    intro i hi
    rw [show D (tag x) x = fderiv ℝ (patch i) x from (ha i hi).2.1.symm]
    exact ((hs i).differentiable (by norm_num) x).hasFDerivAt
  have hd (x : E) : HasFDerivAt (fun y => D (tag y) y) (H (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag D x I _ hloc (fun i hi => (ha i hi).2.1) ?_
    intro i hi
    rw [show H (tag x) x = fderiv ℝ (D i) x from (ha i hi).2.2.symm]
    exact ((hs' i).differentiable (by norm_num) x).hasFDerivAt
  have hH : Continuous (fun y => H (tag y) y) := by
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨I, hloc, ha⟩ := hglue x
    exact grid_continuousAt_of_pieces tag H x I hloc (fun i hi => (ha i hi).2.2)
      (fun i _ => ((hs' i).continuous_fderiv (by norm_num)).continuousAt)
  refine (contDiff_succ_iff_fderiv (n := 1)).2
    ⟨fun x => (hf x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => patch (tag x) x) = (fun x => D (tag x) x) from
    funext fun x => (hf x).fderiv]
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
  rwa [show fderiv ℝ (fun x => D (tag x) x) = (fun x => H (tag x) x) from
    funext fun x => (hd x).fderiv]

end
end ConstrSOSP

open Filter
open scoped Topology

namespace GridJoin

private abbrev Plane := Fin 2 → ℝ

private noncomputable def jet (p : Plane) (f : Plane → ℝ) :=
  (f p, fderiv ℝ f p, fderiv ℝ (fderiv ℝ f) p)

private theorem jet_eq {p : Plane} {f g : Plane → ℝ} :
    jet p f = jet p g ↔ f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
      fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p := by
  simp [jet]

private noncomputable def sides (k : ℤ) (t : ℝ) : Finset ℤ :=
  insert k (if t = (k : ℝ) then {k - 1} else ∅)

private theorem mem_sides {k n : ℤ} {t : ℝ} :
    n ∈ sides k t ↔ n = k ∨ (n + 1 = k ∧ t = (k : ℝ)) := by
  have pred_eq : n = k - 1 ↔ n + 1 = k := by omega
  by_cases ht : t = (k : ℝ) <;> simp [sides, ht, pred_eq]

private theorem local_tags
    (idx : ℝ → ℤ)
    (hi : ∀ t : ℝ, ∀ᶠ u in 𝓝 t, idx u = idx t ∨ (idx u + 1 = idx t ∧ t = (idx t : ℝ)))
    (patch : ℤ → ℤ → Plane → ℝ)
    (hvert : ∀ a b p, p 0 = ((a+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch (a+1) b))
    (hhoriz : ∀ a b p, p 1 = ((b+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch a (b+1)))
    (p : Plane) :
    ∃ I : Finset (ℤ × ℤ), (∀ᶠ y in 𝓝 p, (idx (y 0), idx (y 1)) ∈ I) ∧
      ∀ i ∈ I, jet p (patch i.1 i.2) = jet p (patch (idx (p 0)) (idx (p 1))) := by
  let a := idx (p 0)
  let b := idx (p 1)
  refine ⟨(sides a (p 0)).product (sides b (p 1)), ?_, ?_⟩
  · have h0 := (continuous_apply (0 : Fin 2)).continuousAt (x := p)
    have h1 := (continuous_apply (1 : Fin 2)).continuousAt (x := p)
    filter_upwards [h0 (hi (p 0)), h1 (hi (p 1))] with y hy0 hy1
    exact Finset.mem_product.mpr ⟨mem_sides.mpr hy0, mem_sides.mpr hy1⟩
  · rintro ⟨k,l⟩ h
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp h
    change k ∈ sides a (p 0) at hk
    change l ∈ sides b (p 1) at hl
    change jet p (patch k l) = jet p (patch a b)
    calc
      _ = jet p (patch a l) := by
        rcases mem_sides.mp hk with e | ⟨e, hx⟩
        · rw [e]
        · change k + 1 = a at e
          change p 0 = (a : ℝ) at hx
          rw [← e] at hx ⊢
          exact hvert k l p hx
      _ = _ := by
        rcases mem_sides.mp hl with e | ⟨e, hy⟩
        · rw [e]
        · change l + 1 = b at e
          change p 1 = (b : ℝ) at hy
          rw [← e] at hy ⊢
          exact hhoriz a l p hy

end GridJoin

open ConstrSOSP

private theorem smooth_cell_interp (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) :
    ContDiff ℝ 2 (cellInterp val grad lo hi) := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch val grad
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  change ContDiff ℝ 2 (fun p => patch (tag p).1 (tag p).2 p)
  apply grid_contDiff_two_of_pieces tag (fun i => patch i.1 i.2)
  · exact fun i => GridEdge.patch_smooth val grad i.1 i.2
  · intro p
    obtain ⟨I, hI, hmatch⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical val grad a b z hz))
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal val grad a b z hz)) p
    exact ⟨I, hI, fun i hi' => GridJoin.jet_eq.mp (hmatch i hi')⟩

theorem solution (C : Circuit) (_hC : C.WF) : ContDiff ℝ 2 (fGrid C) :=
  smooth_cell_interp (cornerVal C) (cornerGrad C) 0 (gridN C.n)
