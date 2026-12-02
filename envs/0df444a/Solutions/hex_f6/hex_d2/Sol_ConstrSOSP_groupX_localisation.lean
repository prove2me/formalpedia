-- Prove2me | solution 1 for ConstrSOSP.groupX_localisation
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T14:56:06.027971+00:00
-- url     : https://prove2.me/submissions/acbbd410-edd7-4898-ba10-33f74dd2a634

import Mathlib
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_ba.hex_60.Def_ConstrSOSP_Circuit_app
import Definitions.hex_b8.hex_d0.Def_ConstrSOSP_gridN
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid
import Definitions.hex_02.hex_ad.Def_ApproxVI_euclNorm
import Definitions.hex_73.hex_76.Def_ConstrSOSP_gradVec
import Definitions.hex_cd.hex_db.Def_ConstrSOSP_hessMat
import Definitions.hex_cb.hex_2f.Def_ConstrSOSP_eps0
import Definitions.hex_86.hex_6b.Def_ConstrSOSP_InGroupXCell
import Definitions.hex_22.hex_7f.Def_ConstrSOSP_Dir
import Definitions.hex_42.hex_62.Def_ConstrSOSP_dirGrad
import Definitions.hex_b7.hex_4e.Def_ConstrSOSP_Colour
import Definitions.hex_01.hex_a1.Def_ConstrSOSP_colourPhi
import Definitions.hex_40.hex_5c.Def_ConstrSOSP_cornerGrad
import Definitions.hex_57.hex_f5.Def_ConstrSOSP_cornerVal
import Definitions.hex_06.hex_22.Def_ConstrSOSP_gridArrow
import Definitions.hex_5c.hex_4e.Def_ConstrSOSP_gridColour
import Definitions.hex_14.hex_7a.Def_ConstrSOSP_cellInterp
import Definitions.hex_f6.hex_d6.Def_ConstrSOSP_fsigma
import Definitions.hex_08.hex_09.Def_ConstrSOSP_groupPoly
import Definitions.hex_35.hex_f0.Def_ConstrSOSP_GradCrit
import Definitions.hex_4d.hex_ad.Def_ConstrSOSP_CurvCrit
import Theorems.hex_5e.hex_4f.Thm_ConstrSOSP_proposition_5_3_groups_1_4
import Theorems.hex_48.hex_78.Thm_ConstrSOSP_proposition_5_3_groups_A_E
import Theorems.hex_cb.hex_4a.Thm_ConstrSOSP_proposition_5_3_groups_F_G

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

namespace ConstrSOSP
namespace FrameBoundary
set_option maxHeartbeats 4000000

private theorem natPowCast (n : ℕ) : (↑(2 ^ n : ℕ) : ℤ) = 2 ^ n := by norm_cast

private theorem nEq (n : ℕ) : (gridN n : ℤ) = 6 * (2 : ℤ) ^ n + 6 := by
  simp [gridN]

private theorem nPow (n : ℕ) : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by decide)

theorem left (C : Circuit) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ gridN C.n) :
    gridColour C a b = .orange ∧ gridArrow C a b = .right := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega


theorem bottom (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    gridColour C a b = .green ∧ gridArrow C a b = .up := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

theorem top (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : (gridN C.n : ℤ) - 1 ≤ b) (hb' : b ≤ gridN C.n) :
    gridColour C a b = .orange ∧ gridArrow C a b = .down := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha' hb hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

theorem right (C : Circuit) (a b : ℤ) (ha : (gridN C.n : ℤ) - 1 ≤ a) (ha' : a ≤ gridN C.n)
    (hb : 2 ≤ b) (hb' : b ≤ (gridN C.n : ℤ) - 2) :
    gridColour C a b = .green ∧ gridArrow C a b = .left := by
  have hc := natPowCast C.n
  have hp := nPow C.n
  rw [nEq] at ha ha' hb'
  rw [gridColour, gridArrow]
  constructor <;> (repeat' split) <;> first
    | rfl
    | exfalso
      simp only [InColumns, InSolutions] at *
      try casesm* _ ∨ _, _ ∧ _, (∃ _ : ℕ, _)
      all_goals omega

private theorem nLarge (n : ℕ) : (12 : ℤ) ≤ gridN n := by
  rw [nEq]
  have := nPow n
  omega



theorem leftCorner (C : Circuit) (a b : ℤ) (ha : a ≤ 1) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .orange a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .right := by
  have hn := nLarge C.n
  have h := left C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem bottomCorner (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (hb : b ≤ 1) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .green a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .up := by
  have hn := nLarge C.n
  have h := bottom C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem topCorner (C : Circuit) (a b : ℤ) (ha : 2 ≤ a) (hb : (gridN C.n : ℤ) - 1 ≤ b) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .orange a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .down := by
  have hn := nLarge C.n
  have h := top C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

theorem rightCorner (C : Circuit) (a b : ℤ) (ha : (gridN C.n : ℤ) - 1 ≤ a)
    (hb : 2 ≤ b) (hb' : b ≤ (gridN C.n : ℤ) - 2) :
    cornerVal C a b = colourPhi (gridN C.n : ℝ) .green a b ∧
    gridArrow C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) = .left := by
  have hn := nLarge C.n
  have h := right C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by simp only [cornerVal, h.1], h.2⟩

/-- Every exterior cell has four identical prescriptions or crosses one of the four turning seams. -/
theorem cellCases (C : Circuit) (a b : ℤ)
    (hframe : a < 0 ∨ (gridN C.n : ℤ) ≤ a ∨ b < 0 ∨ (gridN C.n : ℤ) ≤ b) :
    a ≤ 0 ∨
    (2 ≤ a ∧ b ≤ 0) ∨
    (2 ≤ a ∧ (gridN C.n : ℤ) - 1 ≤ b) ∨
    ((gridN C.n : ℤ) - 1 ≤ a ∧ 2 ≤ b ∧ b ≤ (gridN C.n : ℤ) - 3) ∨
    (a = 1 ∧ b ≤ 0) ∨
    (a = 1 ∧ (gridN C.n : ℤ) - 1 ≤ b) ∨
    ((gridN C.n : ℤ) - 1 ≤ a ∧ b = 1) ∨
    ((gridN C.n : ℤ) - 1 ≤ a ∧ b = (gridN C.n : ℤ) - 2) := by
  have hn := nLarge C.n
  omega

end FrameBoundary
end ConstrSOSP

namespace FrameCell

theorem interval (lo hi : ℤ) (k : ℤ) (t : ℝ) (h : lo < hi)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ hi) (hk : k = max lo (min (hi-1) ⌊t⌋)) :
    lo ≤ k ∧ k < hi ∧ (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
  have hl : lo ≤ ⌊t⌋ := Int.le_floor.mpr ht.1
  have hf := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  have hmin : lo ≤ min (hi-1) ⌊t⌋ := le_min (by omega) hl
  rw [max_eq_right hmin] at hk
  rcases le_total (hi-1) ⌊t⌋ with hh | hh
  · rw [min_eq_left hh] at hk
    subst k
    have hc : (↑(hi-1 : ℤ) : ℝ) ≤ ⌊t⌋ := by exact_mod_cast hh
    exact ⟨by omega, by omega, hc.trans hf, by push_cast; linarith [ht.2]⟩
  · rw [min_eq_right hh] at hk
    subst k
    exact ⟨hl, by omega, hf, by linarith⟩

end FrameCell

namespace ConstrSOSP.GroupXInterior

private noncomputable def h (x : ℝ) := 6*x^5-15*x^4+10*x^3
private noncomputable def bb (i : Fin 2) (x : ℝ) := if i=0 then 1-h x else h x
private noncomputable def ww (i : Fin 2) (x : ℝ) :=
  if i=0 then x-6*x^3+8*x^4-3*x^5 else -4*x^3+7*x^4-3*x^5
private noncomputable def qq (x : ℝ) := x^2*(1-x)^2

private theorem bb_bounds (i : Fin 2) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ bb i x ∧ bb i x ≤ 1 := by
  have H (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ h t := by
    rw [show h t = t^3*(1+3*(1-t)+6*(1-t)^2) by unfold h; ring]
    have : 0 ≤ 1-t := by linarith
    positivity
  have h0 := H x hx.1 hx.2
  have h1 := H (1-x) (by linarith [hx.2]) (by linarith [hx.1])
  have he : h (1-x) = 1-h x := by unfold h; ring
  rw [he] at h1
  unfold bb
  split <;> constructor <;> linarith

private theorem ww_bound (i : Fin 2) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    |ww i x| ≤ 20 := by
  have hp (n : ℕ) : 0 ≤ x^n ∧ x^n ≤ 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  unfold ww
  split <;> rw [abs_le] <;> constructor <;> linarith [hp 3, hp 4, hp 5, hx.1, hx.2]

private theorem qq_bound (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : qq x ≤ 1 := by
  unfold qq
  apply mul_le_one₀ (pow_le_one₀ hx.1 hx.2) (sq_nonneg _)
  exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])

private theorem fsigma_lower (v g k : Fin 2 → Fin 2 → ℝ) (T x y : ℝ)
    (hv : ∀ i j, T ≤ v i j) (hg : ∀ i j, |g i j| ≤ 1) (hk : ∀ i j, |k i j| ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    T-161 ≤ fsigma (-1/2) v g k x y := by
  have term (p q r : ℝ) (ha : |p| ≤ 1) (hb : |q| ≤ 20) (hc : |r| ≤ 1) :
      -(20:ℝ) ≤ p*q*r := by
    have ha' : |p| * |q| ≤ 1*20 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    have h' := mul_le_mul ha' hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*20)
    rw [← abs_mul, ← abs_mul] at h'
    exact (abs_le.mp (by simpa using h' : |p*q*r| ≤ 20)).1
  have hbb (i : Fin 2) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) : |bb i s| ≤ 1 := by
    rw [abs_of_nonneg (bb_bounds i s hs).1]
    exact (bb_bounds i s hs).2
  have hl (i j : Fin 2) : T*bb i x*bb j y - 40 ≤
      v i j * bb i x * bb j y + g i j * ww i x * bb j y + k i j * bb i x * ww j y := by
    have t₁ := term _ _ _ (hg i j) (ww_bound i x hx) (hbb j y hy)
    have t₂ := term _ _ _ (hk i j) (ww_bound j y hy) (hbb i x hx)
    have t₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv i j) (bb_bounds i x hx).1) (bb_bounds j y hy).1
    linarith
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, (T*bb i x*bb j y-40)) ≤
      ∑ i : Fin 2, ∑ j : Fin 2, (v i j*bb i x*bb j y+g i j*ww i x*bb j y+k i j*bb i x*ww j y) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hl i j
  have he : (∑ i : Fin 2, ∑ j : Fin 2, (T*bb i x*bb j y-40)) = T-160 := by
    simp [Fin.sum_univ_two, bb]; ring
  rw [he] at hsum
  change T-161 ≤ (∑ i : Fin 2, ∑ j : Fin 2, (v i j*bb i x*bb j y+g i j*ww i x*bb j y+k i j*bb i x*ww j y)) + (-1/2)/2*(qq x+qq y)
  linarith [qq_bound x hx, qq_bound y hy]

private theorem boundaryCorner (C : Circuit) (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ gridN C.n) (hb : 0 ≤ b ∧ b ≤ gridN C.n)
    (hx : a ≤ 1 ∨ b ≤ 1 ∨ (gridN C.n : ℤ)-1 ≤ a ∨ (gridN C.n : ℤ)-1 ≤ b) :
    10^6*(gridN C.n : ℝ) ≤ cornerVal C a b := by
  have ha' : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ gridN C.n := by exact_mod_cast ha
  have hb' : 0 ≤ (b:ℝ) ∧ (b:ℝ) ≤ gridN C.n := by exact_mod_cast hb
  have hn : 0 ≤ (gridN C.n : ℝ) := by positivity
  by_cases hL : a ≤ 1
  · rw [(FrameBoundary.leftCorner C a b hL).1,colourPhi]; linarith [ha'.2,hb'.1]
  by_cases hB : b ≤ 1
  · rw [(FrameBoundary.bottomCorner C a b (by omega) hB).1,colourPhi]; linarith [ha'.1,hb'.2]
  by_cases hT : (gridN C.n : ℤ)-1 ≤ b
  · rw [(FrameBoundary.topCorner C a b (by omega) hT).1,colourPhi]; linarith [ha'.2,hb'.1]
  rw [(FrameBoundary.rightCorner C a b (by omega) (by omega) (by omega)).1,colourPhi]
  linarith [ha'.1,hb'.2]

private theorem gradBound (C : Circuit) (a b : ℤ) (i : Fin 2) : |cornerGrad C a b i| ≤ 1 := by
  unfold cornerGrad
  generalize gridArrow C _ _ = d
  cases d <;> fin_cases i <;> norm_num [dirGrad]

private theorem atWitness (C : Circuit) (h1 : 1 < C.app 1)
    (hN : 12 ≤ gridN C.n) :
    fGrid C ![4,2] = 10^4*(gridN C.n : ℝ)-6 := by
  have hNi : (12:ℤ) ≤ gridN C.n := by exact_mod_cast hN
  have hpow : 1 ≤ 2^C.n := Nat.one_le_pow _ _ (by decide)
  have hcol : InColumns C 1 := ⟨le_rfl,hpow,by omega⟩
  have hblue : gridColour C 4 2 = .blue := by
    rw [gridColour, if_pos]
    exact Or.inr (Or.inl ⟨1,hcol,by norm_num,rfl⟩)
  have ha : max 0 (min ((gridN C.n:ℤ)-1) 4) = 4 := by omega
  have hb : max 0 (min ((gridN C.n:ℤ)-1) 2) = 2 := by omega
  have he : fGrid C ![4,2] = cornerVal C 4 2 := by
    simp only [fGrid,cellInterp, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    norm_num [ha,hb,fsigma,Fin.sum_univ_two]
  rw [he,cornerVal, show min (gridN C.n:ℤ) (max 0 4) = 4 by omega,
    show min (gridN C.n:ℤ) (max 0 2) = 2 by omega, hblue,colourPhi]
  push_cast
  ring

theorem minimizer (C : Circuit) (h1 : 1 < C.app 1) (hN : 12 ≤ gridN C.n)
    (p : Fin 2 → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ (gridN C.n : ℝ))
    (hmin : ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (gridN C.n : ℝ)) → fGrid C p ≤ fGrid C w) :
    ∀ i, 0 < p i ∧ p i < (gridN C.n : ℝ) := by
  have hNi : (12:ℤ) ≤ gridN C.n := by exact_mod_cast hN
  have hNr : (12:ℝ) ≤ gridN C.n := by exact_mod_cast hN
  let idx (s : ℝ) := max (0:ℤ) (min ((gridN C.n:ℤ)-1) ⌊s⌋)
  let a := idx (p 0)
  let b := idx (p 1)
  have cells (i : Fin 2) := FrameCell.interval 0 (gridN C.n) (idx (p i)) (p i) (by omega) (by simpa using box i) rfl
  obtain ⟨al,au,ap,pa⟩ := cells 0
  obtain ⟨bl,bu,bp,pb⟩ := cells 1
  change 0 ≤ a at al
  change a < (gridN C.n : ℤ) at au
  change (a:ℝ) ≤ p 0 at ap
  change p 0 ≤ (a:ℝ)+1 at pa
  change 0 ≤ b at bl
  change b < (gridN C.n : ℤ) at bu
  change (b:ℝ) ≤ p 1 at bp
  change p 1 ≤ (b:ℝ)+1 at pb
  have ar : 0 ≤ (a:ℝ) ∧ (a:ℝ)+1 ≤ gridN C.n := by exact_mod_cast (show 0 ≤ a ∧ a+1 ≤ (gridN C.n:ℤ) by omega)
  have br : 0 ≤ (b:ℝ) ∧ (b:ℝ)+1 ≤ gridN C.n := by exact_mod_cast (show 0 ≤ b ∧ b+1 ≤ (gridN C.n:ℤ) by omega)
  have witness := hmin ![4,2] (by intro i; fin_cases i <;> norm_num <;> linarith)
  rw [atWitness C h1 hN] at witness
  intro i
  by_contra! hc
  have edge : a = 0 ∨ b = 0 ∨ a+1 = (gridN C.n : ℤ) ∨ b+1 = (gridN C.n : ℤ) := by
    have er : (a:ℝ) = 0 ∨ (b:ℝ) = 0 ∨ (a:ℝ)+1 = gridN C.n ∨ (b:ℝ)+1 = gridN C.n := by
      by_contra! ht
      have al' := lt_of_le_of_ne ar.1 ht.1.symm
      have bl' := lt_of_le_of_ne br.1 ht.2.1.symm
      have au' := lt_of_le_of_ne ar.2 ht.2.2.1
      have bu' := lt_of_le_of_ne br.2 ht.2.2.2
      fin_cases i <;> dsimp at hc <;> have := hc (by linarith) <;> linarith
    exact_mod_cast er
  have hv (i j : Fin 2) := boundaryCorner C (a+(i:ℕ)) (b+(j:ℕ))
    (by have := i.isLt; constructor <;> omega) (by have := j.isLt; constructor <;> omega)
    (by have := i.isLt; have := j.isLt; omega)
  have bound := fsigma_lower (fun i j : Fin 2 => cornerVal C (a+(i:ℕ)) (b+(j:ℕ)))
    (fun i j => cornerGrad C (a+(i:ℕ)) (b+(j:ℕ)) 0) (fun i j => cornerGrad C (a+(i:ℕ)) (b+(j:ℕ)) 1)
    _ (p 0-a) (p 1-b) hv (fun _ _ => gradBound _ _ _ _) (fun _ _ => gradBound _ _ _ _)
    (by constructor <;> linarith) (by constructor <;> linarith)
  change 10^6*(gridN C.n:ℝ)-161 ≤ fGrid C p at bound
  linarith

end ConstrSOSP.GroupXInterior

namespace ConstrSOSP.CookLocal

/-- A six-wide grid band can meet only these two column (or corridor) indices. -/
def candidates (u : ℤ) : List ℕ := [(u / 6).toNat, (u / 6 + 1).toNat]

theorem mem_candidates {u : ℤ} {k : ℕ} (lo : -5 ≤ u - 6 * (k : ℤ))
    (hi : u - 6 * (k : ℤ) ≤ 5) : k ∈ candidates u := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem localOne (a : ℤ) (P : ℕ → Prop)
    (h : ∀ k, P k → -5 ≤ a-6*(k : ℤ) ∧ a-6*(k : ℤ) ≤ 5) :
    (∃ k, P k) ↔ ∃ k ∈ candidates a, P k := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, mem_candidates (h k hk).1 (h k hk).2, hk⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩

private theorem localTwo (a b : ℤ) (P : ℕ → ℕ → Prop)
    (h : ∀ k l, P k l → (-5 ≤ a-6*(k : ℤ) ∧ a-6*(k : ℤ) ≤ 5) ∧
      (-5 ≤ b-6*(l : ℤ) ∧ b-6*(l : ℤ) ≤ 5)) :
    (∃ k l, P k l) ↔ ∃ k ∈ candidates a, ∃ l ∈ candidates b, P k l := by
  constructor
  · rintro ⟨k,l,hkl⟩
    obtain ⟨⟨ha₀,ha₁⟩,hb₀,hb₁⟩ := h k l hkl
    exact ⟨k, mem_candidates ha₀ ha₁, l, mem_candidates hb₀ hb₁, hkl⟩
  · rintro ⟨k,_,l,_,hkl⟩
    exact ⟨k,l,hkl⟩

local instance (C : Circuit) (k : ℕ) : Decidable (InColumns C k) := by
  unfold InColumns
  infer_instance
local instance (C : Circuit) (k : ℕ) : Decidable (InSolutions C k) := by
  unfold InSolutions
  infer_instance

def colour  (C : Circuit) (a b : ℤ) : Colour :=
  if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) then
    Colour.blue
  else if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 2 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 4 : ℤ) ∧ b = 2) then
    Colour.black
  else if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 0 ≤ b ∧ b ≤ 1) ∨
      ((6 * 2 ^ C.n + 5 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 4 : ℤ)) then
    Colour.green
  else if (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ (6 * 2 ^ C.n + 6 : ℤ)) ∨
      (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ (6 * 2 ^ C.n + 5 : ℤ) ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 6 : ℤ)) then
    Colour.orange
  else
    Colour.red

theorem colour_eq (C : Circuit) (a b : ℤ) : gridColour C a b = colour C a b := by
  have eq0 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 3 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 3 ≤ b ∧
        b ≤ (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq1 : (∃ k : ℕ, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ a = (6 * k - 2 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2⟩ := hp
    omega
  have eq2 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ (6 * k + 1 : ℤ) ≤ b ∧ b ≤ (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hp
    omega
  have eq3 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hp
    omega
  have eq4 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ (6 * l + 1 : ℤ) ≤ b ∧ b ≤ (6 * l + 2 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := hp
    omega
  have eq5 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq6 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hp
    omega
  simp only [gridColour, colour, eq0, eq1, eq2, eq3, eq4, eq5, eq6]

def arrow  (C : Circuit) (a b : ℤ) : Dir :=
  if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 0 ≤ b ∧ b ≤ 1) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ∨
      (∃ k ∈ candidates a, ∃ l ∈ candidates b, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) then
    Dir.up
  else if (∃ k ∈ candidates a, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 2 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 4 : ℤ) ∧ b = 2) ∨
      ((6 * 2 ^ C.n + 5 : ℤ) ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 4 : ℤ)) then
    Dir.left
  else if (2 ≤ a ∧ a ≤ (6 * 2 ^ C.n + 6 : ℤ) ∧ (6 * 2 ^ C.n + 5 : ℤ) ≤ b ∧
        b ≤ (6 * 2 ^ C.n + 6 : ℤ)) ∨
      (a = (6 * 2 ^ C.n + 4 : ℤ) ∧ 3 ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ∨
      (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ∨
      (∃ k ∈ candidates a, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) then
    Dir.down
  else
    Dir.right

theorem arrow_eq (C : Circuit) (a b : ℤ) : gridArrow C a b = arrow C a b := by
  have eq0 : (∃ k : ℕ, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧ 2 ≤ b ∧
        b ≤ (6 * k + 1 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq1 : (∃ k : ℕ, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) ↔ (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        b = (6 * k + 2 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq2 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ k < C.app k ∧ InColumns C (C.app k) ∧
        (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * k + 1 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := hp
    omega
  have eq3 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧
        k < C.app l ∧ l < k ∧ (6 * k + 1 : ℤ) ≤ a ∧ a ≤ (6 * k + 2 : ℤ) ∧
        b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := hp
    omega
  have eq4 : (∃ k l : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ InColumns C l ∧
        InColumns C (C.app l) ∧ k < C.app l ∧ l < k ∧ (6 * k - 3 : ℤ) ≤ a ∧
        a ≤ (6 * k + 2 : ℤ) ∧ b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hp
    omega
  have eq5 : (∃ k l : ℕ, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) ↔ (∃ k ∈ candidates a, ∃ l ∈ candidates b, InColumns C k ∧ 1 ≤ l ∧ l ≤ 2 ^ C.n ∧ InColumns C (C.app l) ∧
        k ≤ C.app l ∧ l < k ∧ a = (6 * k - 3 : ℤ) ∧ b = (6 * l + 1 : ℤ)) := by
    apply localTwo a b
    intro k l hp
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hp
    omega
  have eq6 : (∃ k : ℕ, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, InColumns C k ∧ (6 * k : ℤ) ≤ a ∧ a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  have eq7 : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) ↔ (∃ k ∈ candidates a, 1 ≤ k ∧ k ≤ 2 ^ C.n ∧ ¬ InColumns C k ∧ (6 * k - 4 : ℤ) ≤ a ∧
        a ≤ (6 * k + 1 : ℤ) ∧ b = 2) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hp
    omega
  have eq8 : (∃ k : ℕ, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) ↔ (∃ k ∈ candidates a, InSolutions C k ∧ (6 * k - 2 : ℤ) ≤ a ∧ a ≤ (6 * k - 1 : ℤ) ∧
        (6 * k + 3 : ℤ) ≤ b ∧ b ≤ (6 * 2 ^ C.n + 4 : ℤ)) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3, v4⟩ := hp
    omega
  have eq9 : (∃ k : ℕ, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) ↔ (∃ k ∈ candidates a, InColumns C k ∧ 1 < k ∧ a = (6 * k - 5 : ℤ) ∧ b = 3) := by
    apply localOne a
    intro k hp
    obtain ⟨v0, v1, v2, v3⟩ := hp
    omega
  simp only [gridArrow, arrow, eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9]

def clamped (C : Circuit) (a : ℤ) := min (gridN C.n : ℤ) (max 0 a)

def value (C : Circuit) (a b : ℤ) : ℚ :=
  let n : ℚ := gridN C.n
  match colour C (clamped C a) (clamped C b) with
  | .blue => 10^4*n-a-b
  | .black => (10^6+1)*n+a-b
  | .red => 10^4*(10^4-2)*n-a+b
  | .green => 10^15*n+a-b
  | .orange => 10^16*n-a+b

def direction (C : Circuit) (a b : ℤ) : Dir :=
  arrow C (clamped C a) (clamped C b)

theorem value_cast (C : Circuit) (a b : ℤ) : (value C a b : ℝ) = cornerVal C a b := by
  unfold value cornerVal clamped
  rw [colour_eq]
  cases colour C (min (gridN C.n : ℤ) (max 0 a)) (min (gridN C.n : ℤ) (max 0 b)) <;>
    simp [colourPhi] <;> norm_num

theorem direction_eq (C : Circuit) (a b : ℤ) :
    dirGrad (direction C a b) = cornerGrad C a b := by
  unfold direction cornerGrad clamped
  rw [arrow_eq]

end ConstrSOSP.CookLocal

namespace ConstrSOSP.GroupXOrbit

structure Cell where
  c : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  C : Dir
  D : Dir
  A : Dir
  B : Dir

def Cell.reflectArrow : Dir → Dir
  | .left => .right | .right => .left | .up => .up | .down => .down

def Cell.swapArrow : Dir → Dir
  | .left => .down | .down => .left | .up => .right | .right => .up

def Cell.negArrow : Dir → Dir
  | .left => .right | .right => .left | .up => .down | .down => .up

def Cell.flip (s : Cell) : Cell :=
  ⟨s.d,s.c,s.b,s.a,reflectArrow s.D,reflectArrow s.C,reflectArrow s.B,reflectArrow s.A⟩

def Cell.swap (s : Cell) : Cell :=
  ⟨s.c,s.a,s.d,s.b,swapArrow s.C,swapArrow s.A,swapArrow s.D,swapArrow s.B⟩

noncomputable def Cell.neg (s : Cell) : Cell :=
  ⟨-s.c,-s.d,-s.a,-s.b,negArrow s.C,negArrow s.D,negArrow s.A,negArrow s.B⟩

noncomputable def Cell.shift (s : Cell) (k : ℝ) : Cell :=
  ⟨k+s.c,k+s.d,k+s.a,k+s.b,s.C,s.D,s.A,s.B⟩

noncomputable def Cell.poly (s : Cell) (σ : ℝ) :=
  groupPoly σ s.c s.d s.a s.b s.C s.D s.A s.B

private theorem flip0 (d : Dir) : dirGrad (Cell.reflectArrow d) 0 = -(dirGrad d 0) := by
  cases d <;> norm_num [Cell.reflectArrow,dirGrad]
private theorem flip1 (d : Dir) : dirGrad (Cell.reflectArrow d) 1 = dirGrad d 1 := by
  cases d <;> norm_num [Cell.reflectArrow,dirGrad]
private theorem swap0 (d : Dir) : dirGrad (Cell.swapArrow d) 0 = dirGrad d 1 := by
  cases d <;> norm_num [Cell.swapArrow,dirGrad]
private theorem swap1 (d : Dir) : dirGrad (Cell.swapArrow d) 1 = dirGrad d 0 := by
  cases d <;> norm_num [Cell.swapArrow,dirGrad]
private theorem neg0 (d : Dir) : dirGrad (Cell.negArrow d) 0 = -(dirGrad d 0) := by
  cases d <;> norm_num [Cell.negArrow,dirGrad]
private theorem neg1 (d : Dir) : dirGrad (Cell.negArrow d) 1 = -(dirGrad d 1) := by
  cases d <;> norm_num [Cell.negArrow,dirGrad]

private noncomputable def b (x : ℝ) := 6*x^5-15*x^4+10*x^3
private noncomputable def l (x : ℝ) := x-6*x^3+8*x^4-3*x^5
private noncomputable def r (x : ℝ) := -4*x^3+7*x^4-3*x^5
private noncomputable def q (x : ℝ) := x^2*(1-x)^2

private theorem bref (x : ℝ) : b (1-x) = 1-b x := by unfold b; ring
private theorem lref (x : ℝ) : l (1-x) = -r x := by unfold l r; ring
private theorem rref (x : ℝ) : r (1-x) = -l x := by unfold l r; ring
private theorem qref (x : ℝ) : q (1-x) = q x := by unfold q; ring

private theorem poly_eq (s : Cell) (σ x y : ℝ) :
    s.poly σ x y =
      (s.c*(1-b x)*(1-b y) + dirGrad s.C 0*l x*(1-b y) + dirGrad s.C 1*(1-b x)*l y) +
      (s.a*(1-b x)*b y + dirGrad s.A 0*l x*b y + dirGrad s.A 1*(1-b x)*r y) +
      ((s.d*b x*(1-b y) + dirGrad s.D 0*r x*(1-b y) + dirGrad s.D 1*b x*l y) +
      (s.b*b x*b y + dirGrad s.B 0*r x*b y + dirGrad s.B 1*b x*r y)) + σ/2*(q x+q y) := by
  simp [Cell.poly,groupPoly,fsigma,Fin.sum_univ_two,b,l,r,q]

theorem Cell.poly_flip (s : Cell) (σ x y : ℝ) : s.flip.poly σ x y = s.poly σ (1-x) y := by
  simp only [poly_eq,Cell.flip,flip0,flip1,bref,lref,rref,qref]
  ring

theorem Cell.poly_swap (s : Cell) (σ x y : ℝ) : s.swap.poly σ x y = s.poly σ y x := by
  simp only [poly_eq,Cell.swap,swap0,swap1]
  ring

theorem Cell.poly_neg (s : Cell) (σ x y : ℝ) : s.neg.poly (-σ) x y = -(s.poly σ x y) := by
  simp only [poly_eq,Cell.neg,neg0,neg1]
  ring

theorem Cell.poly_shift (s : Cell) (k σ x y : ℝ) : (s.shift k).poly σ x y = k+s.poly σ x y := by
  simp only [poly_eq,Cell.shift]
  ring

abbrev GradEverywhere (s : Cell) (σ ε : ℝ) : Prop :=
  ∀ x y : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → GradCrit (s.poly σ) ε x y

abbrev Excluded (s : Cell) (σ ε : ℝ) : Prop :=
  ∀ x y : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) →
    GradCrit (s.poly σ) ε x y ∨ CurvCrit (s.poly σ) ε x y

theorem flipGrad {s : Cell} {σ ε : ℝ} (hg : GradEverywhere s σ ε) : GradEverywhere s.flip σ ε := by
  intro x y hx hy
  have h := hg (1-x) y (by constructor <;> linarith [hx.1,hx.2]) hy
  unfold GradCrit at *
  simp only [Cell.poly_flip]
  rw [deriv_comp_const_sub (fun t => s.poly σ t y) 1 x, abs_neg]
  exact h

theorem swapGrad {s : Cell} {σ ε : ℝ} (hg : GradEverywhere s σ ε) : GradEverywhere s.swap σ ε := by
  intro x y hx hy
  have h := hg y x hy hx
  unfold GradCrit at *
  simpa only [Cell.poly_swap, or_comm] using h.symm

theorem negGrad {s : Cell} {σ ε : ℝ} (hg : GradEverywhere s σ ε) : GradEverywhere s.neg (-σ) ε := by
  intro x y hx hy
  have h := hg x y hx hy
  unfold GradCrit at *
  simpa only [Cell.poly_neg, deriv.fun_neg, abs_neg] using h

theorem shiftGrad {s : Cell} {σ ε : ℝ} (k : ℝ) (hg : GradEverywhere s σ ε) :
    GradEverywhere (s.shift k) σ ε := by
  intro x y hx hy
  have h := hg x y hx hy
  unfold GradCrit at *
  simpa only [Cell.poly_shift, deriv_const_add] using h

theorem shiftExcl {s : Cell} {σ ε : ℝ} (k : ℝ) (hg : Excluded s σ ε) : Excluded (s.shift k) σ ε := by
  intro x y hx hy
  have h := hg x y hx hy
  unfold GradCrit CurvCrit at *
  simpa only [Cell.poly_shift, deriv_const_add, deriv_const_add'] using h

end ConstrSOSP.GroupXOrbit

open Polynomial
namespace Grid54
open ConstrSOSP
inductive B where | b0 | b1 | w0 | w1 | q | one

private noncomputable def P : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: l => C (c : ℝ) + X * P l

private def coeff : B → ℕ → List ℤ
  | .b0, 0 => [1, 0, 0, -10, 15, -6]
  | .b0, 1 => [0, 0, -30, 60, -30]
  | .b0, 2 => [0, -60, 180, -120]
  | .b0, 3 => [-60, 360, -360]
  | .b1, 0 => [0, 0, 0, 10, -15, 6]
  | .b1, 1 => [0, 0, 30, -60, 30]
  | .b1, 2 => [0, 60, -180, 120]
  | .b1, 3 => [60, -360, 360]
  | .w0, 0 => [0, 1, 0, -6, 8, -3]
  | .w0, 1 => [1, 0, -18, 32, -15]
  | .w0, 2 => [0, -36, 96, -60]
  | .w0, 3 => [-36, 192, -180]
  | .w1, 0 => [0, 0, 0, -4, 7, -3]
  | .w1, 1 => [0, 0, -12, 28, -15]
  | .w1, 2 => [0, -24, 84, -60]
  | .w1, 3 => [-24, 168, -180]
  | .q, 0 => [0, 0, 1, -2, 1]
  | .q, 1 => [0, 2, -6, 4]
  | .q, 2 => [2, -12, 12]
  | .q, 3 => [-12, 24]
  | .one, 0 => [1]
  | .one, 1 => []
  | .one, 2 => []
  | .one, 3 => []
  | _, _ => []

noncomputable def v (b : B) (k : ℕ) (t : ℝ) : ℝ := (P (coeff b k)).eval t

private theorem derP (b : B) (k : ℕ) (hk : k < 3) :
    derivative (P (coeff b k)) = P (coeff b (k+1)) := by
  interval_cases k <;> cases b <;> norm_num [coeff, P, derivative_add, derivative_mul, C_ofNat] <;> ring

theorem derV (b : B) (k : ℕ) (hk : k < 3) (t : ℝ) :
    HasDerivAt (v b k) (v b (k+1) t) t := by
  unfold v
  rw [← derP b k hk]
  exact Polynomial.hasDerivAt _ _

private def radius : List ℤ → ℝ
  | [] => 0
  | c :: l => |(c : ℝ)| + radius l

private theorem boundP (l : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |(P l).eval t| ≤ radius l := by
  induction l with
  | nil => simp [P, radius]
  | cons c l ih =>
    simp only [P, eval_add, eval_C, eval_mul, eval_X, radius]
    apply (abs_add_le _ _).trans
    gcongr
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

def K : ℕ → ℝ | 0 => 32 | 1 => 120 | 2 => 360 | 3 => 780 | _ => 0

theorem boundV (b : B) (k : ℕ) (hk : k ≤ 3) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    |v b k t| ≤ K k := by
  apply (boundP (coeff b k) (by simpa [abs_of_nonneg ht.1] using ht.2)).trans
  interval_cases k <;> cases b <;> norm_num [coeff, radius, K]

def bb (i : Fin 2) := if i=0 then B.b0 else B.b1
def ww (i : Fin 2) := if i=0 then B.w0 else B.w1

noncomputable def J (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (x y : ℝ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
      (z i j * v (bb i) r x * v (bb j) s y
        + g i j * v (ww i) r x * v (bb j) s y
        + h i j * v (bb i) r x * v (ww j) s y)) +
      (-1/4) * (v .q r x * v .one s y + v .one r x * v .q s y)

theorem Jbase (z g h : Fin 2 → Fin 2 → ℝ) (x y : ℝ) :
    J z g h 0 0 x y = fsigma (-1/2) z g h x y := by
  simp [J, fsigma, v, P, coeff, bb, ww, Fin.sum_univ_two]
  ring

theorem Jdx (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (hr : r < 3) (x y : ℝ) :
    HasDerivAt (fun t => J z g h r s t y) (J z g h (r+1) s x y) x := by
  unfold J
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).add ?_
  · exact ((((derV _ _ hr _).const_mul _).mul_const _).add
       (((derV _ _ hr _).const_mul _).mul_const _)).add
       (((derV _ _ hr _).const_mul _).mul_const _)
  · exact (((derV _ _ hr _).mul_const _).add ((derV _ _ hr _).mul_const _)).const_mul _

theorem Jdy (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (hs : s < 3) (x y : ℝ) :
    HasDerivAt (fun t => J z g h r s x t) (J z g h r (s+1) x y) y := by
  unfold J
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).add ?_
  · exact ((((derV _ _ hs _).const_mul _).add ((derV _ _ hs _).const_mul _))).add
       ((derV _ _ hs _).const_mul _)
  · exact (((derV _ _ hs _).const_mul _).add ((derV _ _ hs _).const_mul _)).const_mul _

end Grid54

open Set Filter
open scoped Topology
namespace Grid54
open ConstrSOSP

abbrev E := Fin 2 → ℝ
abbrev Vtab (V : ℤ → ℤ → ℝ) (a b : ℤ) (i j : Fin 2) := V (a+(i:ℕ)) (b+(j:ℕ))
abbrev Gtab (G : ℤ → ℤ → E) (a b : ℤ) (c i j : Fin 2) := G (a+(i:ℕ)) (b+(j:ℕ)) c
noncomputable def patch (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ) (r s : ℕ) (p : E) :=
  J (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s (p 0-a) (p 1-b)

@[local fun_prop] private theorem eval_smooth (P : Polynomial ℝ) : ContDiff ℝ 2 (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa using! hf.add hg
  | monomial n a => simpa using! contDiff_const.mul (contDiff_id.pow n)

private theorem patch_smooth (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ) (r s : ℕ) :
    ContDiff ℝ 2 (patch V G a b r s) := by
  unfold patch J v
  fun_prop

private theorem axis {F : E → ℝ} (p : E) (i : Fin 2) (x : ℝ)
    (h : DifferentiableAt ℝ F p) :
    gradVec F p i = deriv (fun t : ℝ => F (p + (t-x) • Pi.single i 1)) x := by
  let e : E := Pi.single i 1
  have hline : HasDerivAt (fun s : ℝ => p + (s-x) • e) e x := by
    simpa using ((((hasDerivAt_id x).sub_const x).smul_const e).const_add p)
  have hd : HasFDerivAt F (fderiv ℝ F p) (p + (x-x) • e) := by simpa using h.hasFDerivAt
  exact (hd.comp_hasDerivAt x hline).deriv.symm

def dx (i : Fin 2) : ℕ := if i=0 then 1 else 0
def dy (i : Fin 2) : ℕ := if i=0 then 0 else 1

theorem gradPatch (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ)
    (r s : ℕ) (hr : r<3) (hs : s<3) (i : Fin 2) (p : E) :
    gradVec (patch V G a b r s) p i = patch V G a b (r+dx i) (s+dy i) p := by
  have hf := (patch_smooth V G a b r s).differentiable (by norm_num) p
  fin_cases i
  · change gradVec (patch V G a b r s) p 0 = _
    rw [axis p 0 (p 0-a) hf]
    have h := (Jdx (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s hr (p 0-a) (p 1-b)).deriv
    convert h using 1
    · congr 1
      funext t
      simp [patch]
      ring_nf
    · simp [patch, dx, dy]
  · change gradVec (patch V G a b r s) p 1 = _
    rw [axis p 1 (p 1-b) hf]
    have h := (Jdy (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s hs (p 0-a) (p 1-b)).deriv
    convert h using 1
    · congr 1
      funext t
      simp [patch]
      ring_nf
    · simp [patch, dx, dy]

def tile (a b : ℤ) : Set E :=
  Set.pi Set.univ fun i => Set.Icc ((![a,b] i:ℤ):ℝ) (((![a,b] i:ℤ):ℝ)+1)

theorem inTile (a b : ℤ) (p : E) :
    p ∈ tile a b ↔ (a:ℝ) ≤ p 0 ∧ p 0 ≤ a+1 ∧ (b:ℝ) ≤ p 1 ∧ p 1 ≤ b+1 := by
  change (∀ i, i ∈ (Set.univ : Set (Fin 2)) → _ ≤ p i ∧ p i ≤ _) ↔ _
  simp [Fin.forall_fin_succ, and_assoc]

private theorem tileUD (a b : ℤ) : UniqueDiffOn ℝ (tile a b) := by
  apply UniqueDiffOn.pi
  intro i _
  exact uniqueDiffOn_Icc (by linarith)

private theorem restrict_grad (T : Set E) (hT : UniqueDiffOn ℝ T) (F Q : E → ℝ)
    (hf : Differentiable ℝ F) (hq : Differentiable ℝ Q) (he : T.EqOn F Q) (i : Fin 2) :
    T.EqOn (fun p => gradVec F p i) (fun p => gradVec Q p i) := by
  intro p hp
  have hD := (hT p hp).eq (hf p).hasFDerivAt.hasFDerivWithinAt
    ((hq p).hasFDerivAt.hasFDerivWithinAt.congr' he hp)
  exact DFunLike.congr_fun hD (Pi.single i 1)

theorem active0 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) :
    (tile a b).EqOn (cellInterp V G lo hi) (patch V G a b 0 0) := by
  let U : Set E := Set.pi Set.univ fun i => Set.Ioo ((![a,b] i : ℤ):ℝ) (((![a,b] i : ℤ):ℝ)+1)
  have he : U.EqOn (cellInterp V G lo hi) (patch V G a b 0 0) := by
    intro p hp
    have hx : (a:ℝ)<p 0 ∧ p 0 < a+1 := hp 0 (Set.mem_univ _)
    have hy : (b:ℝ)<p 1 ∧ p 1 < b+1 := hp 1 (Set.mem_univ _)
    have step (t : ℝ) (k : ℤ) (hk : lo ≤ k ∧ k < hi) (ht : (k:ℝ)<t ∧ t < k+1) :
        max lo (min (hi-1) ⌊t⌋) = k := by
      have he : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1.le,ht.2⟩
      omega
    unfold cellInterp patch
    rw [step _ _ ha hx, step _ _ hb hy, Jbase]
  have hcl : closure U = tile a b := by
    unfold U tile
    rw [closure_pi_set]
    congr 1
    funext i
    exact closure_Ioo (by linarith)
  rw [← hcl]
  exact he.closure hf.continuous (patch_smooth V G a b 0 0).continuous

theorem active1 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) (j : Fin 2) :
    (tile a b).EqOn (fun p => gradVec (cellInterp V G lo hi) p j) (patch V G a b (dx j) (dy j)) := by
  intro p hp
  have h := restrict_grad _ (tileUD a b) _ _ (hf.differentiable (by norm_num))
    ((patch_smooth V G a b 0 0).differentiable (by norm_num)) (active0 V G lo hi a b ha hb hf) j hp
  exact h.trans (by simpa using gradPatch V G a b 0 0 (by decide) (by decide) j p)

theorem active2 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) (i j : Fin 2) :
    (tile a b).EqOn (fun p => hessMat (cellInterp V G lo hi) p i j)
      (patch V G a b (dx j + dx i) (dy j + dy i)) := by
  intro p hp
  have hd : Differentiable ℝ (fun w => gradVec (cellInterp V G lo hi) w j) := by
    unfold gradVec
    exact ((hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).clm_apply (differentiable_const _)
  have h := restrict_grad _ (tileUD a b) _ _ hd
    ((patch_smooth V G a b (dx j) (dy j)).differentiable (by norm_num))
    (active1 V G lo hi a b ha hb hf j) i hp
  exact h.trans (gradPatch _ _ _ _ _ _ (by unfold dx; split <;> decide)
    (by unfold dy; split <;> decide) i p)
end Grid54

namespace ConstrSOSP.GroupXOrbit
open Grid54

noncomputable def grid (C : Circuit) (a b : ℤ) : Cell :=
  ⟨CookLocal.value C a b, CookLocal.value C (a+1) b, CookLocal.value C a (b+1),
   CookLocal.value C (a+1) (b+1),CookLocal.direction C a b,CookLocal.direction C (a+1) b,
   CookLocal.direction C a (b+1),CookLocal.direction C (a+1) (b+1)⟩

private noncomputable abbrev jets (C : Circuit) (a b : ℤ) :=
  J (Vtab (cornerVal C) a b) (Gtab (cornerGrad C) a b 0) (Gtab (cornerGrad C) a b 1)

private theorem actual (C : Circuit) (a b : ℤ) (x y : ℝ) :
    (grid C a b).poly (-1/2) x y = jets C a b 0 0 x y := by
  unfold jets
  rw [Jbase]
  unfold Cell.poly grid groupPoly
  congr 1
  all_goals funext i j; fin_cases i <;> fin_cases j <;>
    simp [CookLocal.value_cast, CookLocal.direction_eq, Vtab, Gtab]

theorem excludesSOSP (C : Circuit) (a b : ℤ)
    (ha : 0 ≤ a ∧ a < gridN C.n) (hb : 0 ≤ b ∧ b < gridN C.n)
    (hf : ContDiff ℝ 2 (fGrid C)) (p : E) (hp : p ∈ tile a b)
    (ε : ℝ) (hg : ApproxVI.euclNorm (gradVec (fGrid C) p) ≤ ε)
    (hH : ∀ u : Fin 2 → ℝ, ApproxVI.euclNorm u = 1 →
      -ε ≤ u ⬝ᵥ Matrix.mulVec (hessMat (fGrid C) p) u) :
    ¬ Excluded (grid C a b) (-1/2) ε := by
  intro hc
  let Jc := jets C a b
  let x := p 0 - (a:ℝ)
  let y := p 1 - (b:ℝ)
  have hp' := (inTile a b p).mp hp
  have hx : 0 ≤ x ∧ x ≤ 1 := by dsimp [x]; constructor <;> linarith [hp'.1,hp'.2.1]
  have hy : 0 ≤ y ∧ y ≤ 1 := by dsimp [y]; constructor <;> linarith [hp'.2.2.1,hp'.2.2.2]
  have d₁ (r s : ℕ) (hr : r < 3) (x y : ℝ) :
      deriv (fun t => Jc r s t y) x = Jc (r+1) s x y := (Jdx _ _ _ r s hr x y).deriv
  have d₂ (r s : ℕ) (hs : s < 3) (x y : ℝ) :
      deriv (fun t => Jc r s x t) y = Jc r (s+1) x y := (Jdy _ _ _ r s hs x y).deriv
  have grad (i : Fin 2) : gradVec (fGrid C) p i = Jc (dx i) (dy i) x y :=
    active1 _ _ _ _ a b ha hb hf i hp
  have hess (i j : Fin 2) : hessMat (fGrid C) p i j = Jc (dx j+dx i) (dy j+dy i) x y :=
    active2 _ _ _ _ a b ha hb hf i j hp
  have he : (grid C a b).poly (-1/2) = Jc 0 0 := funext fun _ => funext fun _ => actual .. 
  rcases hc x y hx hy with G | H
  · unfold GradCrit at G
    rw [he,d₁ 0 0 (by decide),d₂ 0 0 (by decide)] at G
    have bound (i : Fin 2) : |gradVec (fGrid C) p i| ≤ ε := by
      apply le_trans _ hg
      unfold ApproxVI.euclNorm
      rw [Fin.sum_univ_two]
      fin_cases i <;> dsimp <;> apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2 <;>
        rw [sq_abs] <;> nlinarith [sq_nonneg (gradVec (fGrid C) p 0),sq_nonneg (gradVec (fGrid C) p 1)]
    have l := bound 0
    have r := bound 1
    rw [grad] at l r
    norm_num [dx,dy] at l r G
    exact G.elim (not_lt_of_ge l) (not_lt_of_ge r)
  · obtain ⟨u,v,unit,hneg⟩ := H
    rw [he] at hneg
    have dxx : deriv (deriv (fun t => Jc 0 0 t y)) x = Jc 2 0 x y := by
      rw [show deriv (fun t => Jc 0 0 t y) = fun t => Jc 1 0 t y from funext fun t => d₁ 0 0 (by decide) t y]
      exact d₁ 1 0 (by decide) _ _
    have dyy : deriv (deriv (fun t => Jc 0 0 x t)) y = Jc 0 2 x y := by
      rw [show deriv (fun t => Jc 0 0 x t) = fun t => Jc 0 1 x t from funext fun t => d₂ 0 0 (by decide) x t]
      exact d₂ 0 1 (by decide) _ _
    have dxy : deriv (fun t => deriv (fun s => Jc 0 0 s t) x) y = Jc 1 1 x y := by
      simp only [d₁ 0 0 (by decide)]
      exact d₂ 1 0 (by decide) _ _
    rw [dxx,dyy,dxy] at hneg
    have hu : ApproxVI.euclNorm ![u,v] = 1 := by simp [ApproxVI.euclNorm,Fin.sum_univ_two,unit]
    have hv := hH ![u,v] hu
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,hess] at hv
    norm_num [dx,dy] at hv
    linarith

def IndexedX (C : Circuit) (a b : ℤ) : Prop :=
  ∃ k r : ℕ, InSolutions C k ∧ 1 ≤ r ∧ r ≤ 3 ∧
    a = 6*(k:ℤ)-r ∧ b = 6*(k:ℤ)+2

theorem localisation_from_cover (C : Circuit) (ε : ℝ) (hf : ContDiff ℝ 2 (fGrid C))
    (cover : ∀ (a b : ℤ), 0 ≤ a ∧ a < gridN C.n → 0 ≤ b ∧ b < gridN C.n →
      IndexedX C a b ∨ Excluded (grid C a b) (-1/2) ε) (p : E)
    (hp : ∀ i, 0 < p i ∧ p i < gridN C.n) (hg : ApproxVI.euclNorm (gradVec (fGrid C) p) ≤ ε)
    (hH : ∀ u : Fin 2 → ℝ, ApproxVI.euclNorm u = 1 →
      -ε ≤ u ⬝ᵥ Matrix.mulVec (hessMat (fGrid C) p) u) : InGroupXCell C p := by
  let a := ⌊p 0⌋
  let b := ⌊p 1⌋
  have bounds (i : Fin 2) : 0 ≤ ⌊p i⌋ ∧ ⌊p i⌋ < (gridN C.n:ℤ) :=
    ⟨Int.floor_nonneg.mpr (hp i).1.le, Int.floor_lt.mpr (by simpa using (hp i).2)⟩
  have box := (inTile a b p).mpr ⟨Int.floor_le _, (Int.lt_floor_add_one _).le,
    Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  rcases cover a b (bounds 0) (bounds 1) with hX | he
  · obtain ⟨k,r,ks,hr,hr',ha,hb⟩ := hX
    have ax : (a:ℝ) = 6*(k:ℝ)-r := by exact_mod_cast ha
    have by' : (b:ℝ) = 6*(k:ℝ)+2 := by exact_mod_cast hb
    obtain ⟨x0,x1,y0,y1⟩ := (inTile a b p).mp box
    refine ⟨k,ks,r,hr,hr',?_,?_,?_,?_⟩ <;> linarith
  · exact (excludesSOSP C a b (bounds 0) (bounds 1) hf p box ε hg hH he).elim

end ConstrSOSP.GroupXOrbit

namespace ConstrSOSP.GroupXPatterns

def tag (c : Colour) (d : Dir) : ℕ :=
  4*(match c with | .blue => 0 | .black => 1 | .red => 2 | .green => 3 | .orange => 4) +
    (match d with | .right => 0 | .up => 1 | .left => 2 | .down => 3)

def point (C : Circuit) (a b : ℤ) : ℕ := tag (CookLocal.colour C a b) (CookLocal.arrow C a b)

def allowed (a b c d : ℕ) : Bool :=
  (a == 0 && b == 0 && c == 8 && d == 0) ||
  (a == 0 && b == 0 && c == 8 && d == 8) ||
  (a == 0 && b == 1 && c == 0 && d == 0) ||
  (a == 0 && b == 1 && c == 0 && d == 1) ||
  (a == 0 && b == 1 && c == 1 && d == 1) ||
  (a == 1 && b == 1 && c == 0 && d == 0) ||
  (a == 1 && b == 1 && c == 0 && d == 1) ||
  (a == 1 && b == 1 && c == 1 && d == 1) ||
  (a == 1 && b == 5 && c == 1 && d == 1) ||
  (a == 1 && b == 8 && c == 1 && d == 1) ||
  (a == 1 && b == 8 && c == 1 && d == 8) ||
  (a == 14 && b == 14 && c == 14 && d == 14) ||
  (a == 14 && b == 14 && c == 19 && d == 19) ||
  (a == 13 && b == 13 && c == 1 && d == 5) ||
  (a == 13 && b == 13 && c == 14 && d == 14) ||
  (a == 13 && b == 13 && c == 13 && d == 13) ||
  (a == 13 && b == 13 && c == 6 && d == 14) ||
  (a == 13 && b == 13 && c == 6 && d == 6) ||
  (a == 13 && b == 13 && c == 6 && d == 8) ||
  (a == 13 && b == 13 && c == 5 && d == 6) ||
  (a == 13 && b == 13 && c == 8 && d == 1) ||
  (a == 13 && b == 13 && c == 8 && d == 8) ||
  (a == 6 && b == 14 && c == 11 && d == 14) ||
  (a == 6 && b == 6 && c == 8 && d == 11) ||
  (a == 6 && b == 6 && c == 8 && d == 8) ||
  (a == 6 && b == 8 && c == 11 && d == 8) ||
  (a == 5 && b == 6 && c == 1 && d == 8) ||
  (a == 19 && b == 19 && c == 19 && d == 19) ||
  (a == 16 && b == 13 && c == 16 && d == 13) ||
  (a == 16 && b == 13 && c == 16 && d == 8) ||
  (a == 16 && b == 19 && c == 16 && d == 19) ||
  (a == 16 && b == 16 && c == 16 && d == 16) ||
  (a == 16 && b == 8 && c == 16 && d == 19) ||
  (a == 16 && b == 8 && c == 16 && d == 8) ||
  (a == 11 && b == 14 && c == 19 && d == 19) ||
  (a == 11 && b == 14 && c == 11 && d == 14) ||
  (a == 11 && b == 11 && c == 19 && d == 19) ||
  (a == 11 && b == 11 && c == 11 && d == 11) ||
  (a == 11 && b == 8 && c == 19 && d == 19) ||
  (a == 11 && b == 8 && c == 11 && d == 8) ||
  (a == 11 && b == 8 && c == 8 && d == 8) ||
  (a == 8 && b == 0 && c == 1 && d == 1) ||
  (a == 8 && b == 0 && c == 8 && d == 0) ||
  (a == 8 && b == 0 && c == 8 && d == 8) ||
  (a == 8 && b == 1 && c == 0 && d == 1) ||
  (a == 8 && b == 1 && c == 8 && d == 0) ||
  (a == 8 && b == 11 && c == 19 && d == 19) ||
  (a == 8 && b == 11 && c == 8 && d == 11) ||
  (a == 8 && b == 11 && c == 8 && d == 8) ||
  (a == 8 && b == 8 && c == 1 && d == 1) ||
  (a == 8 && b == 8 && c == 19 && d == 19) ||
  (a == 8 && b == 8 && c == 8 && d == 0) ||
  (a == 8 && b == 8 && c == 8 && d == 1) ||
  (a == 8 && b == 8 && c == 8 && d == 8)


abbrev Allowed (C : Circuit) (a b : ℤ) : Prop :=
  allowed (point C a b) (point C (a+1) b) (point C a (b+1)) (point C (a+1) (b+1)) = true

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
noncomputable def v00 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ ((2^C.n) + 1)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ 0) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .down else .right)))

noncomputable def v01 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ 0) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ l = k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right)))

noncomputable def v02 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if ((InColumns C k ∧ l = 0)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ ¬ InColumns C k ∧ l = 0)) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) then .black else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((InColumns C k ∧ l = 0)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ ¬ InColumns C k ∧ l = 0)) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v03 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v04 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v05 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v06 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ ((2^C.n) + 1) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v10 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ ((2^C.n) + 1)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ 0) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .down else .right)))

noncomputable def v11 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ l = k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right)))

noncomputable def v12 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if ((InColumns C k ∧ l = 0)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ ¬ InColumns C k ∧ l = 0)) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) then .black else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((InColumns C k ∧ l = 0)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ ¬ InColumns C k ∧ l = 0)) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v13 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InColumns C (k + 1) ∧ 1 < (k + 1) ∧ l = 0)) then .down else .right))

noncomputable def v14 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v15 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v16 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ 0 ∧ l ≤ (2^C.n)) ∨ (1 ≤ k ∧ k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (1 ≤ k ∧ k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v20 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .down else .right)))

noncomputable def v21 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ l = k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right)))

noncomputable def v22 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ l ≤ k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k)) ∨ ((1 ≤ k ∧ k ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ k < (C.app l) ∧ l < k ∧ ¬ InColumns C k)) then .blue else (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) then .black else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v23 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v24 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v25 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v26 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ k ∧ k ≤ 2^C.n ∧ k < (C.app k) ∧ InColumns C (C.app k) ∧ k ≤ l ∧ (l + 1) ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v30 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .down else .right)))

noncomputable def v31 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) ∨ ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ 2^C.n ∧ InColumns C (C.app l) ∧ (k + 1) ≤ (C.app l) ∧ l < (k + 1))) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right)))

noncomputable def v32 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) then .black else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v33 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v34 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v35 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v36 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v40 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) ∨ (k = (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v41 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v42 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((InColumns C (k + 1) ∧ l = 0)) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) then .black else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((InColumns C (k + 1) ∧ l ≤ k)) ∨ ((InSolutions C (k + 1) ∧ l = (k + 1))) then .up else (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l = 0) ∨ (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v43 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v44 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v45 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ (l + 1) ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ (l + 1) ≤ (2^C.n))) then .down else .right)))

noncomputable def v46 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if (((2^C.n) + 1) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) ∨ (k = (2^C.n) ∧ (l + 1) ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ (l + 1) ≤ (2^C.n))) then .down else .right)))

noncomputable def v50 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v51 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v52 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ 1 ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if ((InColumns C (k + 1) ∧ l = 0)) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ (k + 1) ≤ (2^C.n) ∧ l = 0) then .black else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((InColumns C (k + 1) ∧ l ≤ k)) ∨ ((InSolutions C (k + 1) ∧ l = (k + 1))) then .up else (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ (k + 1) ≤ (2^C.n) ∧ l = 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 2) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v53 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v54 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ l ≤ (2^C.n))) then .down else .right)))

noncomputable def v55 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ (l + 1) ≤ (2^C.n))) then .down else .right)))

noncomputable def v56 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((InColumns C (k + 1) ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((InColumns C (k + 1) ∧ l ≤ k)) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) ∨ ((InSolutions C (k + 1) ∧ (k + 1) ≤ l ∧ (l + 1) ≤ (2^C.n))) then .down else .right)))

noncomputable def v60 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 2) ≤ l ∧ l ≤ (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ ((2^C.n) + 1)) then .down else .right)))

noncomputable def v61 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if (k ≤ (2^C.n) ∧ l ≤ 0) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ l = (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .up else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ 1 ≤ l ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right)))

noncomputable def v62 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ (k + 1))) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ InColumns C l ∧ InColumns C (C.app l) ∧ (k + 1) < (C.app l) ∧ l < (k + 1) ∧ ¬ InColumns C (k + 1))) then .blue else (if ((InColumns C (k + 1) ∧ l = 0)) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ (k + 1) ≤ (2^C.n) ∧ l = 0) then .black else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red)))) (if ((InColumns C (k + 1) ∧ l = 0)) ∨ ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ ¬ InColumns C (k + 1) ∧ l = 0)) ∨ ((2^C.n) ≤ k ∧ (k + 1) ≤ (2^C.n) ∧ l = 0) ∨ ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v63 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v64 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ l ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ ((2^C.n) + 1) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v65 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

noncomputable def v66 (C : Circuit) (k l : ℕ) : ℕ := by
  classical
  exact tag (if ((1 ≤ (k + 1) ∧ (k + 1) ≤ 2^C.n ∧ (k + 1) < (C.app (k + 1)) ∧ InColumns C (C.app (k + 1)) ∧ (k + 1) ≤ l ∧ l ≤ k)) then .blue else (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .green else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .orange else .red))) (if ((2^C.n) ≤ k ∧ k ≤ (2^C.n) ∧ (l + 1) ≤ (2^C.n)) then .left else (if (k ≤ (2^C.n) ∧ (2^C.n) ≤ l ∧ l ≤ (2^C.n)) then .down else .right))

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
theorem num0 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num1 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num2 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+0)) ↔ (1 ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num3 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num4 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num5 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num6 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num7 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num8 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num9 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num10 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num11 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num12 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+0)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num13 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num14 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num15 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+0)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num16 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num17 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num18 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num19 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num20 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num21 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num22 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num23 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num24 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num25 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num26 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num27 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num28 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+0)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num29 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num30 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+0)) ↔ (1 ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num31 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ ((2^C.n) + 1)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num32 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num33 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ 1) ↔ (l ≤ 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num34 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+0)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num35 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+0)) ↔ (1 ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num36 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num37 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+0)) ↔ (((2^C.n) + 1) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num38 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ ((2^C.n) + 1)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num39 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num40 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) ≤ 1) ↔ (k ≤ 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num41 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+0)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num42 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num43 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+0)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num44 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num45 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num46 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num47 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num48 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num49 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*((l:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num50 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num51 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num52 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num53 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num54 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+0)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num55 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+0)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num56 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num57 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num58 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+0) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num59 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+1)) ↔ (1 ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num60 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num61 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num62 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num63 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+1)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num64 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+1)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num65 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num66 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num67 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num68 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num69 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num70 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ 1) ↔ (l ≤ 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num71 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+1)) ↔ (1 ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num72 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num73 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+1)) ↔ (((2^C.n) + 1) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num74 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num75 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num76 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num77 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num78 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num79 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*((k:ℕ):ℤ) + 1)) ↔ (l = k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num80 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l = (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num81 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*((l:ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num82 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num83 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+1)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num84 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+1)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num85 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num86 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+2)) ↔ (1 ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num87 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num88 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num89 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = 2) ↔ (l = 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num90 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+2)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num91 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+2)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num92 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num93 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num94 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num95 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num96 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num97 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num98 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num99 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num100 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+2)) ↔ (((2^C.n) + 1) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num101 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num102 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num103 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num104 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*((k:ℕ):ℤ) + 2)) ↔ (l = k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num105 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l = (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num106 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num107 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num108 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*((l:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num109 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num110 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+2)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num111 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+2)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num112 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num113 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num114 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num115 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num116 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num117 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+3)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num118 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+3)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num119 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num120 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num121 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num122 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num123 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num124 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num125 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num126 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num127 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+3)) ↔ (((2^C.n) + 1) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num128 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num129 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num130 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num131 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num132 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num133 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num134 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num135 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*((l:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num136 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num137 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+3)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num138 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+3)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num139 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = 3) ↔ (l = 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num140 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num141 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num142 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num143 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num144 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+4)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num145 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+4)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num146 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num147 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num148 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+4)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num149 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num150 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num151 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num152 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num153 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num154 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+4)) ↔ (((2^C.n) + 1) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num155 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num156 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num157 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num158 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num159 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num160 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num161 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num162 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*((l:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num163 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num164 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+4)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num165 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+4)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num166 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num167 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num168 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num169 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num170 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num171 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+5)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num172 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+5)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num173 (C : Circuit) (k l : ℕ) : ((6*((l:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num174 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*((l:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num175 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num176 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num177 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num178 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num179 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num180 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(2:ℤ)^C.n + 4)) ↔ ((l + 1) ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num181 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+5)) ↔ ((2^C.n) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num182 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num183 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num184 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num185 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num186 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num187 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num188 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num189 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*((l:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num190 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num191 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+5)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num192 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+5)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num193 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num194 (C : Circuit) (k l : ℕ) : (3 ≤ (6*(l:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num195 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num196 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num197 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = 2) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num198 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+6)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num199 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+6)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num200 (C : Circuit) (k l : ℕ) : ((6*(((l + 1):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num201 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((l + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num202 (C : Circuit) (k l : ℕ) : ((6*(((l + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num203 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((l + 2):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num204 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(l:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num205 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num206 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(l:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num207 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(2:ℤ)^C.n + 4)) ↔ ((l + 1) ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num208 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(l:ℤ)+6)) ↔ ((2^C.n) ≤ l) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num209 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (l ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num210 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ ((l + 1) ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num211 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (l ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num212 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num213 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num214 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num215 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num216 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((l + 1):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num217 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((l + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num218 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+6)) ↔ (k ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num219 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+6)) ↔ ((k + 1) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num220 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = 3) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num221 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num222 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num223 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num224 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num225 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num226 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num227 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num228 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num229 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num230 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num231 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num232 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num233 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num234 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num235 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num236 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num237 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num238 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num239 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+1)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num240 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num241 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+1)) ↔ (1 ≤ k) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num242 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num243 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+1)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num244 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num245 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) ≤ 1) ↔ (k ≤ 0) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num246 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num247 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num248 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num249 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num250 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num251 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num252 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+1) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num253 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num254 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num255 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num256 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num257 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num258 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num259 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num260 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num261 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num262 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num263 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num264 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num265 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num266 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num267 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num268 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num269 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num270 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num271 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+2)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num272 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num273 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num274 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num275 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+2)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num276 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num277 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num278 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num279 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num280 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num281 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num282 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num283 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num284 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+2) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num285 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num286 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num287 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num288 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num289 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num290 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num291 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num292 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num293 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num294 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num295 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num296 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num297 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num298 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num299 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num300 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num301 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num302 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num303 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+3)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num304 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num305 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num306 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num307 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+3)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num308 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num309 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num310 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num311 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num312 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num313 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num314 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num315 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num316 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+3) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num317 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num318 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num319 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num320 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num321 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num322 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num323 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num324 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num325 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+4)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num326 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num327 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num328 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+4)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num329 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num330 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num331 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+4)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num332 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num333 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num334 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num335 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+4)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num336 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*(2:ℤ)^C.n + 4)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num337 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num338 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num339 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+4)) ↔ (((2^C.n) + 1) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num340 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num341 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num342 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num343 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+4)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num344 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num345 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num346 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*(2:ℤ)^C.n + 4)) ↔ (k = (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num347 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num348 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+4) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num349 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num350 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*((k:ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num351 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num352 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num353 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*((k:ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num354 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num355 (C : Circuit) (k l : ℕ) : (6*((k:ℕ):ℤ) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num356 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*((k:ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num357 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num358 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num359 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num360 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num361 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num362 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*((k:ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num363 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num364 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num365 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num366 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num367 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+5)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num368 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*(2:ℤ)^C.n + 4)) ↔ ((k + 1) ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num369 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num370 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num371 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+5)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num372 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num373 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num374 (C : Circuit) (k l : ℕ) : ((6*((k:ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num375 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+5)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num376 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*((k:ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num377 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num378 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num379 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*((k:ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num380 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+5) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num381 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num382 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 1):ℕ):ℤ) - 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num383 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) - 3) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num384 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 2):ℕ):ℤ) - 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num385 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num386 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 1):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num387 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 2):ℕ):ℤ) - 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num388 (C : Circuit) (k l : ℕ) : (6*(((k + 1):ℕ):ℤ) ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num389 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 1):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num390 (C : Circuit) (k l : ℕ) : (6*(((k + 2):ℕ):ℤ) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num391 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num392 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+0)) ↔ ((k + 3) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num393 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num394 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num395 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num396 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 1):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num397 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) - 1) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num398 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num399 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num400 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) - 4) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num401 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 2) ≤ (6*(k:ℤ)+6)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num402 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(2:ℤ)^C.n + 4)) ↔ ((k + 1) ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num403 (C : Circuit) (k l : ℕ) : (2 ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num404 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ (6*(2:ℤ)^C.n + 6)) ↔ (k ≤ (2^C.n)) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num405 (C : Circuit) (k l : ℕ) : ((6*(2:ℤ)^C.n + 5) ≤ (6*(k:ℤ)+6)) ↔ ((2^C.n) ≤ k) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num406 (C : Circuit) (k l : ℕ) : (0 ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num407 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) ≤ 1) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num408 (C : Circuit) (k l : ℕ) : ((6*(((k + 1):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+6)) ↔ (True) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num409 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) - 2) ≤ (6*(k:ℤ)+6)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num410 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num411 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num412 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+0) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num413 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 1):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num414 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 2):ℕ):ℤ) - 3)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num415 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(2:ℤ)^C.n + 4)) ↔ (False) := by
  have hp : ((2^C.n : ℕ):ℤ) = (2:ℤ)^C.n := by norm_cast
  constructor <;> intro h <;> (first | trivial | omega)

theorem num416 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+0)) ↔ ((k + 3) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num417 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 1):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num418 (C : Circuit) (k l : ℕ) : ((6*(k:ℤ)+6) = (6*(((k + 2):ℕ):ℤ) - 5)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num419 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num420 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+1)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num421 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num422 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num423 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+1) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l = (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num424 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+1)) ↔ ((k + 3) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num425 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num426 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+2)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num427 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num428 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l = (k + 2)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num429 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+2) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num430 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+2)) ↔ ((k + 3) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num431 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num432 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+3)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num433 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num434 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num435 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+3) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num436 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+3)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num437 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num438 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+4)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num439 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num440 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num441 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+4) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num442 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+4)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num443 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num444 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+5)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num445 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num446 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num447 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+5) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num448 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+5)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num449 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num450 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 1) ≤ (6*(l:ℤ)+6)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num451 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) ≤ (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (l ≤ (k + 1)) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num452 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((k + 2):ℕ):ℤ) + 2)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num453 (C : Circuit) (k l : ℕ) : ((6*(l:ℤ)+6) = (6*(((k + 2):ℕ):ℤ) + 1)) ↔ (False) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem num454 (C : Circuit) (k l : ℕ) : ((6*(((k + 2):ℕ):ℤ) + 3) ≤ (6*(l:ℤ)+6)) ↔ ((k + 2) ≤ l) := by
  constructor <;> intro h <;> (first | trivial | omega)

theorem cand0 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+0) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand1 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+1) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand2 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+2) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand3 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+3) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand4 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+4) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand5 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+5) = [k,(k + 1)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega

theorem cand6 (k : ℕ) : CookLocal.candidates (6*(k:ℤ)+6) = [(k + 1),(k + 2)] := by unfold CookLocal.candidates; congr 1 <;> first | omega | congr 1 <;> omega
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex00 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+0) = v00 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num2 C k l),(num3 C k l),(num4 C k l),(num5 C k l),(num6 C k l),(num7 C k l),(num8 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num12 C k l),(num13 C k l),(num14 C k l),(num15 C k l),(num16 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num32 C k l),(num33 C k l),(num34 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num42 C k l),(num43 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num54 C k l),(num55 C k l),(num56 C k l),(num57 C k l),(num58 C k l),v00,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex01 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+1) = v01 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num59 C k l),(num60 C k l),(num4 C k l),(num5 C k l),(num61 C k l),(num7 C k l),(num62 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num63 C k l),(num13 C k l),(num14 C k l),(num64 C k l),(num16 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num69 C k l),(num70 C k l),(num34 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num75 C k l),(num43 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num83 C k l),(num84 C k l),(num56 C k l),(num85 C k l),(num58 C k l),v01,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex02 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+2) = v02 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num86 C k l),(num87 C k l),(num4 C k l),(num5 C k l),(num88 C k l),(num7 C k l),(num89 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num90 C k l),(num13 C k l),(num14 C k l),(num91 C k l),(num16 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num96 C k l),(num97 C k l),(num34 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num102 C k l),(num43 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num110 C k l),(num111 C k l),(num56 C k l),(num112 C k l),(num58 C k l),v02,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex03 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+3) = v03 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num113 C k l),(num114 C k l),(num4 C k l),(num5 C k l),(num115 C k l),(num7 C k l),(num116 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num117 C k l),(num13 C k l),(num14 C k l),(num118 C k l),(num16 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num123 C k l),(num124 C k l),(num34 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num129 C k l),(num43 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num137 C k l),(num138 C k l),(num56 C k l),(num139 C k l),(num58 C k l),v03,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex04 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+4) = v04 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num140 C k l),(num141 C k l),(num4 C k l),(num5 C k l),(num142 C k l),(num7 C k l),(num143 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num144 C k l),(num13 C k l),(num14 C k l),(num145 C k l),(num16 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num150 C k l),(num151 C k l),(num34 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num156 C k l),(num43 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num164 C k l),(num165 C k l),(num56 C k l),(num166 C k l),(num58 C k l),v04,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex05 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+5) = v05 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num167 C k l),(num168 C k l),(num4 C k l),(num5 C k l),(num169 C k l),(num7 C k l),(num170 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num171 C k l),(num13 C k l),(num14 C k l),(num172 C k l),(num16 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num177 C k l),(num178 C k l),(num34 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num183 C k l),(num43 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num191 C k l),(num192 C k l),(num56 C k l),(num193 C k l),(num58 C k l),v05,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex06 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+0) (6*(l:ℤ)+6) = v06 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand0,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num0 C k l),(num1 C k l),(num194 C k l),(num195 C k l),(num4 C k l),(num5 C k l),(num196 C k l),(num7 C k l),(num197 C k l),(num9 C k l),(num10 C k l),(num11 C k l),(num198 C k l),(num13 C k l),(num14 C k l),(num199 C k l),(num16 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num21 C k l),(num22 C k l),(num23 C k l),(num24 C k l),(num25 C k l),(num26 C k l),(num27 C k l),(num28 C k l),(num29 C k l),(num30 C k l),(num31 C k l),(num204 C k l),(num205 C k l),(num34 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num39 C k l),(num40 C k l),(num41 C k l),(num210 C k l),(num43 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num51 C k l),(num52 C k l),(num53 C k l),(num218 C k l),(num219 C k l),(num56 C k l),(num220 C k l),(num58 C k l),v06,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex10 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+0) = v10 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num2 C k l),(num3 C k l),(num223 C k l),(num224 C k l),(num6 C k l),(num225 C k l),(num8 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num12 C k l),(num229 C k l),(num230 C k l),(num15 C k l),(num231 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num32 C k l),(num33 C k l),(num243 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num42 C k l),(num247 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num54 C k l),(num55 C k l),(num251 C k l),(num57 C k l),(num252 C k l),v10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex11 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+1) = v11 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num59 C k l),(num60 C k l),(num223 C k l),(num224 C k l),(num61 C k l),(num225 C k l),(num62 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num63 C k l),(num229 C k l),(num230 C k l),(num64 C k l),(num231 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num69 C k l),(num70 C k l),(num243 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num75 C k l),(num247 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num83 C k l),(num84 C k l),(num251 C k l),(num85 C k l),(num252 C k l),v11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex12 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+2) = v12 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num86 C k l),(num87 C k l),(num223 C k l),(num224 C k l),(num88 C k l),(num225 C k l),(num89 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num90 C k l),(num229 C k l),(num230 C k l),(num91 C k l),(num231 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num96 C k l),(num97 C k l),(num243 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num102 C k l),(num247 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num110 C k l),(num111 C k l),(num251 C k l),(num112 C k l),(num252 C k l),v12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex13 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+3) = v13 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num113 C k l),(num114 C k l),(num223 C k l),(num224 C k l),(num115 C k l),(num225 C k l),(num116 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num117 C k l),(num229 C k l),(num230 C k l),(num118 C k l),(num231 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num123 C k l),(num124 C k l),(num243 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num129 C k l),(num247 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num137 C k l),(num138 C k l),(num251 C k l),(num139 C k l),(num252 C k l),v13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex14 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+4) = v14 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num140 C k l),(num141 C k l),(num223 C k l),(num224 C k l),(num142 C k l),(num225 C k l),(num143 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num144 C k l),(num229 C k l),(num230 C k l),(num145 C k l),(num231 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num150 C k l),(num151 C k l),(num243 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num156 C k l),(num247 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num164 C k l),(num165 C k l),(num251 C k l),(num166 C k l),(num252 C k l),v14,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex15 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+5) = v15 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num167 C k l),(num168 C k l),(num223 C k l),(num224 C k l),(num169 C k l),(num225 C k l),(num170 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num171 C k l),(num229 C k l),(num230 C k l),(num172 C k l),(num231 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num177 C k l),(num178 C k l),(num243 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num183 C k l),(num247 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num191 C k l),(num192 C k l),(num251 C k l),(num193 C k l),(num252 C k l),v15,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex16 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+1) (6*(l:ℤ)+6) = v16 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand1,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num221 C k l),(num222 C k l),(num194 C k l),(num195 C k l),(num223 C k l),(num224 C k l),(num196 C k l),(num225 C k l),(num197 C k l),(num226 C k l),(num227 C k l),(num228 C k l),(num198 C k l),(num229 C k l),(num230 C k l),(num199 C k l),(num231 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num232 C k l),(num233 C k l),(num234 C k l),(num235 C k l),(num236 C k l),(num237 C k l),(num238 C k l),(num239 C k l),(num240 C k l),(num241 C k l),(num242 C k l),(num204 C k l),(num205 C k l),(num243 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num244 C k l),(num245 C k l),(num246 C k l),(num210 C k l),(num247 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num248 C k l),(num249 C k l),(num250 C k l),(num218 C k l),(num219 C k l),(num251 C k l),(num220 C k l),(num252 C k l),v16,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex20 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+0) = v20 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num2 C k l),(num3 C k l),(num255 C k l),(num256 C k l),(num6 C k l),(num257 C k l),(num8 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num12 C k l),(num261 C k l),(num262 C k l),(num15 C k l),(num263 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num32 C k l),(num33 C k l),(num275 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num42 C k l),(num279 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num54 C k l),(num55 C k l),(num283 C k l),(num57 C k l),(num284 C k l),v20,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex21 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+1) = v21 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num59 C k l),(num60 C k l),(num255 C k l),(num256 C k l),(num61 C k l),(num257 C k l),(num62 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num63 C k l),(num261 C k l),(num262 C k l),(num64 C k l),(num263 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num69 C k l),(num70 C k l),(num275 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num75 C k l),(num279 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num83 C k l),(num84 C k l),(num283 C k l),(num85 C k l),(num284 C k l),v21,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex22 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+2) = v22 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num86 C k l),(num87 C k l),(num255 C k l),(num256 C k l),(num88 C k l),(num257 C k l),(num89 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num90 C k l),(num261 C k l),(num262 C k l),(num91 C k l),(num263 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num96 C k l),(num97 C k l),(num275 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num102 C k l),(num279 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num110 C k l),(num111 C k l),(num283 C k l),(num112 C k l),(num284 C k l),v22,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex23 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+3) = v23 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num113 C k l),(num114 C k l),(num255 C k l),(num256 C k l),(num115 C k l),(num257 C k l),(num116 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num117 C k l),(num261 C k l),(num262 C k l),(num118 C k l),(num263 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num123 C k l),(num124 C k l),(num275 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num129 C k l),(num279 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num137 C k l),(num138 C k l),(num283 C k l),(num139 C k l),(num284 C k l),v23,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex24 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+4) = v24 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num140 C k l),(num141 C k l),(num255 C k l),(num256 C k l),(num142 C k l),(num257 C k l),(num143 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num144 C k l),(num261 C k l),(num262 C k l),(num145 C k l),(num263 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num150 C k l),(num151 C k l),(num275 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num156 C k l),(num279 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num164 C k l),(num165 C k l),(num283 C k l),(num166 C k l),(num284 C k l),v24,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex25 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+5) = v25 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num167 C k l),(num168 C k l),(num255 C k l),(num256 C k l),(num169 C k l),(num257 C k l),(num170 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num171 C k l),(num261 C k l),(num262 C k l),(num172 C k l),(num263 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num177 C k l),(num178 C k l),(num275 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num183 C k l),(num279 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num191 C k l),(num192 C k l),(num283 C k l),(num193 C k l),(num284 C k l),v25,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex26 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+2) (6*(l:ℤ)+6) = v26 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand2,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num253 C k l),(num254 C k l),(num194 C k l),(num195 C k l),(num255 C k l),(num256 C k l),(num196 C k l),(num257 C k l),(num197 C k l),(num258 C k l),(num259 C k l),(num260 C k l),(num198 C k l),(num261 C k l),(num262 C k l),(num199 C k l),(num263 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num264 C k l),(num265 C k l),(num266 C k l),(num267 C k l),(num268 C k l),(num269 C k l),(num270 C k l),(num271 C k l),(num272 C k l),(num273 C k l),(num274 C k l),(num204 C k l),(num205 C k l),(num275 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num276 C k l),(num277 C k l),(num278 C k l),(num210 C k l),(num279 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num280 C k l),(num281 C k l),(num282 C k l),(num218 C k l),(num219 C k l),(num283 C k l),(num220 C k l),(num284 C k l),v26,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex30 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+0) = v30 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num2 C k l),(num3 C k l),(num287 C k l),(num288 C k l),(num6 C k l),(num289 C k l),(num8 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num12 C k l),(num293 C k l),(num294 C k l),(num15 C k l),(num295 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num32 C k l),(num33 C k l),(num307 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num42 C k l),(num311 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num54 C k l),(num55 C k l),(num315 C k l),(num57 C k l),(num316 C k l),v30,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex31 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+1) = v31 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num59 C k l),(num60 C k l),(num287 C k l),(num288 C k l),(num61 C k l),(num289 C k l),(num62 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num63 C k l),(num293 C k l),(num294 C k l),(num64 C k l),(num295 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num69 C k l),(num70 C k l),(num307 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num75 C k l),(num311 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num83 C k l),(num84 C k l),(num315 C k l),(num85 C k l),(num316 C k l),v31,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex32 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+2) = v32 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num86 C k l),(num87 C k l),(num287 C k l),(num288 C k l),(num88 C k l),(num289 C k l),(num89 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num90 C k l),(num293 C k l),(num294 C k l),(num91 C k l),(num295 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num96 C k l),(num97 C k l),(num307 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num102 C k l),(num311 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num110 C k l),(num111 C k l),(num315 C k l),(num112 C k l),(num316 C k l),v32,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex33 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+3) = v33 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num113 C k l),(num114 C k l),(num287 C k l),(num288 C k l),(num115 C k l),(num289 C k l),(num116 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num117 C k l),(num293 C k l),(num294 C k l),(num118 C k l),(num295 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num123 C k l),(num124 C k l),(num307 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num129 C k l),(num311 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num137 C k l),(num138 C k l),(num315 C k l),(num139 C k l),(num316 C k l),v33,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex34 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+4) = v34 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num140 C k l),(num141 C k l),(num287 C k l),(num288 C k l),(num142 C k l),(num289 C k l),(num143 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num144 C k l),(num293 C k l),(num294 C k l),(num145 C k l),(num295 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num150 C k l),(num151 C k l),(num307 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num156 C k l),(num311 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num164 C k l),(num165 C k l),(num315 C k l),(num166 C k l),(num316 C k l),v34,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex35 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+5) = v35 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num167 C k l),(num168 C k l),(num287 C k l),(num288 C k l),(num169 C k l),(num289 C k l),(num170 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num171 C k l),(num293 C k l),(num294 C k l),(num172 C k l),(num295 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num177 C k l),(num178 C k l),(num307 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num183 C k l),(num311 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num191 C k l),(num192 C k l),(num315 C k l),(num193 C k l),(num316 C k l),v35,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex36 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+3) (6*(l:ℤ)+6) = v36 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand3,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num285 C k l),(num286 C k l),(num194 C k l),(num195 C k l),(num287 C k l),(num288 C k l),(num196 C k l),(num289 C k l),(num197 C k l),(num290 C k l),(num291 C k l),(num292 C k l),(num198 C k l),(num293 C k l),(num294 C k l),(num199 C k l),(num295 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num296 C k l),(num297 C k l),(num298 C k l),(num299 C k l),(num300 C k l),(num301 C k l),(num302 C k l),(num303 C k l),(num304 C k l),(num305 C k l),(num306 C k l),(num204 C k l),(num205 C k l),(num307 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num308 C k l),(num309 C k l),(num310 C k l),(num210 C k l),(num311 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num312 C k l),(num313 C k l),(num314 C k l),(num218 C k l),(num219 C k l),(num315 C k l),(num220 C k l),(num316 C k l),v36,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex40 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+0) = v40 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num2 C k l),(num3 C k l),(num319 C k l),(num320 C k l),(num6 C k l),(num321 C k l),(num8 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num12 C k l),(num325 C k l),(num326 C k l),(num15 C k l),(num327 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num32 C k l),(num33 C k l),(num339 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num42 C k l),(num343 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num54 C k l),(num55 C k l),(num347 C k l),(num57 C k l),(num348 C k l),v40,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex41 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+1) = v41 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num59 C k l),(num60 C k l),(num319 C k l),(num320 C k l),(num61 C k l),(num321 C k l),(num62 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num63 C k l),(num325 C k l),(num326 C k l),(num64 C k l),(num327 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num69 C k l),(num70 C k l),(num339 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num75 C k l),(num343 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num83 C k l),(num84 C k l),(num347 C k l),(num85 C k l),(num348 C k l),v41,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex42 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+2) = v42 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num86 C k l),(num87 C k l),(num319 C k l),(num320 C k l),(num88 C k l),(num321 C k l),(num89 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num90 C k l),(num325 C k l),(num326 C k l),(num91 C k l),(num327 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num96 C k l),(num97 C k l),(num339 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num102 C k l),(num343 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num110 C k l),(num111 C k l),(num347 C k l),(num112 C k l),(num348 C k l),v42,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex43 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+3) = v43 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num113 C k l),(num114 C k l),(num319 C k l),(num320 C k l),(num115 C k l),(num321 C k l),(num116 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num117 C k l),(num325 C k l),(num326 C k l),(num118 C k l),(num327 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num123 C k l),(num124 C k l),(num339 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num129 C k l),(num343 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num137 C k l),(num138 C k l),(num347 C k l),(num139 C k l),(num348 C k l),v43,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex44 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+4) = v44 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num140 C k l),(num141 C k l),(num319 C k l),(num320 C k l),(num142 C k l),(num321 C k l),(num143 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num144 C k l),(num325 C k l),(num326 C k l),(num145 C k l),(num327 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num150 C k l),(num151 C k l),(num339 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num156 C k l),(num343 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num164 C k l),(num165 C k l),(num347 C k l),(num166 C k l),(num348 C k l),v44,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex45 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+5) = v45 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num167 C k l),(num168 C k l),(num319 C k l),(num320 C k l),(num169 C k l),(num321 C k l),(num170 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num171 C k l),(num325 C k l),(num326 C k l),(num172 C k l),(num327 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num177 C k l),(num178 C k l),(num339 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num183 C k l),(num343 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num191 C k l),(num192 C k l),(num347 C k l),(num193 C k l),(num348 C k l),v45,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex46 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+4) (6*(l:ℤ)+6) = v46 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand4,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num317 C k l),(num318 C k l),(num194 C k l),(num195 C k l),(num319 C k l),(num320 C k l),(num196 C k l),(num321 C k l),(num197 C k l),(num322 C k l),(num323 C k l),(num324 C k l),(num198 C k l),(num325 C k l),(num326 C k l),(num199 C k l),(num327 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num328 C k l),(num329 C k l),(num330 C k l),(num331 C k l),(num332 C k l),(num333 C k l),(num334 C k l),(num335 C k l),(num336 C k l),(num337 C k l),(num338 C k l),(num204 C k l),(num205 C k l),(num339 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num340 C k l),(num341 C k l),(num342 C k l),(num210 C k l),(num343 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num344 C k l),(num345 C k l),(num346 C k l),(num218 C k l),(num219 C k l),(num347 C k l),(num220 C k l),(num348 C k l),v46,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex50 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+0) = v50 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num2 C k l),(num3 C k l),(num351 C k l),(num352 C k l),(num6 C k l),(num353 C k l),(num8 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num12 C k l),(num357 C k l),(num358 C k l),(num15 C k l),(num359 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num32 C k l),(num33 C k l),(num371 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num42 C k l),(num375 C k l),(num44 C k l),(num45 C k l),(num46 C k l),(num47 C k l),(num48 C k l),(num49 C k l),(num50 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num54 C k l),(num55 C k l),(num379 C k l),(num57 C k l),(num380 C k l),v50,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex51 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+1) = v51 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num59 C k l),(num60 C k l),(num351 C k l),(num352 C k l),(num61 C k l),(num353 C k l),(num62 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num63 C k l),(num357 C k l),(num358 C k l),(num64 C k l),(num359 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num69 C k l),(num70 C k l),(num371 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num75 C k l),(num375 C k l),(num76 C k l),(num77 C k l),(num78 C k l),(num79 C k l),(num80 C k l),(num81 C k l),(num82 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num83 C k l),(num84 C k l),(num379 C k l),(num85 C k l),(num380 C k l),v51,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex52 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+2) = v52 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num86 C k l),(num87 C k l),(num351 C k l),(num352 C k l),(num88 C k l),(num353 C k l),(num89 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num90 C k l),(num357 C k l),(num358 C k l),(num91 C k l),(num359 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num96 C k l),(num97 C k l),(num371 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num102 C k l),(num375 C k l),(num103 C k l),(num104 C k l),(num105 C k l),(num106 C k l),(num107 C k l),(num108 C k l),(num109 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num110 C k l),(num111 C k l),(num379 C k l),(num112 C k l),(num380 C k l),v52,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex53 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+3) = v53 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num113 C k l),(num114 C k l),(num351 C k l),(num352 C k l),(num115 C k l),(num353 C k l),(num116 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num117 C k l),(num357 C k l),(num358 C k l),(num118 C k l),(num359 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num123 C k l),(num124 C k l),(num371 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num129 C k l),(num375 C k l),(num130 C k l),(num131 C k l),(num132 C k l),(num133 C k l),(num134 C k l),(num135 C k l),(num136 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num137 C k l),(num138 C k l),(num379 C k l),(num139 C k l),(num380 C k l),v53,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex54 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+4) = v54 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num140 C k l),(num141 C k l),(num351 C k l),(num352 C k l),(num142 C k l),(num353 C k l),(num143 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num144 C k l),(num357 C k l),(num358 C k l),(num145 C k l),(num359 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num150 C k l),(num151 C k l),(num371 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num156 C k l),(num375 C k l),(num157 C k l),(num158 C k l),(num159 C k l),(num160 C k l),(num161 C k l),(num162 C k l),(num163 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num164 C k l),(num165 C k l),(num379 C k l),(num166 C k l),(num380 C k l),v54,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex55 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+5) = v55 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num167 C k l),(num168 C k l),(num351 C k l),(num352 C k l),(num169 C k l),(num353 C k l),(num170 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num171 C k l),(num357 C k l),(num358 C k l),(num172 C k l),(num359 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num177 C k l),(num178 C k l),(num371 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num183 C k l),(num375 C k l),(num184 C k l),(num185 C k l),(num186 C k l),(num187 C k l),(num188 C k l),(num189 C k l),(num190 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num191 C k l),(num192 C k l),(num379 C k l),(num193 C k l),(num380 C k l),v55,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex56 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+5) (6*(l:ℤ)+6) = v56 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand5,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num349 C k l),(num350 C k l),(num194 C k l),(num195 C k l),(num351 C k l),(num352 C k l),(num196 C k l),(num353 C k l),(num197 C k l),(num354 C k l),(num355 C k l),(num356 C k l),(num198 C k l),(num357 C k l),(num358 C k l),(num199 C k l),(num359 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num360 C k l),(num361 C k l),(num362 C k l),(num363 C k l),(num364 C k l),(num365 C k l),(num366 C k l),(num367 C k l),(num368 C k l),(num369 C k l),(num370 C k l),(num204 C k l),(num205 C k l),(num371 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num372 C k l),(num373 C k l),(num374 C k l),(num210 C k l),(num375 C k l),(num211 C k l),(num212 C k l),(num213 C k l),(num214 C k l),(num215 C k l),(num216 C k l),(num217 C k l),(num376 C k l),(num377 C k l),(num378 C k l),(num218 C k l),(num219 C k l),(num379 C k l),(num220 C k l),(num380 C k l),v56,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

theorem vertex60 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+0) = v60 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand0,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num2 C k l),(num6 C k l),(num383 C k l),(num384 C k l),(num385 C k l),(num386 C k l),(num8 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num15 C k l),(num390 C k l),(num391 C k l),(num392 C k l),(num393 C k l),(num17 C k l),(num18 C k l),(num19 C k l),(num20 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num32 C k l),(num33 C k l),(num405 C k l),(num35 C k l),(num36 C k l),(num37 C k l),(num38 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num44 C k l),(num409 C k l),(num410 C k l),(num46 C k l),(num411 C k l),(num48 C k l),(num412 C k l),(num49 C k l),(num50 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num55 C k l),(num416 C k l),(num417 C k l),(num57 C k l),(num418 C k l),v60,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex61 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+1) = v61 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand1,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num59 C k l),(num61 C k l),(num383 C k l),(num384 C k l),(num419 C k l),(num386 C k l),(num62 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num64 C k l),(num390 C k l),(num391 C k l),(num420 C k l),(num393 C k l),(num65 C k l),(num66 C k l),(num67 C k l),(num68 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num69 C k l),(num70 C k l),(num405 C k l),(num71 C k l),(num72 C k l),(num73 C k l),(num74 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num76 C k l),(num409 C k l),(num421 C k l),(num78 C k l),(num422 C k l),(num80 C k l),(num423 C k l),(num81 C k l),(num82 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num84 C k l),(num424 C k l),(num417 C k l),(num85 C k l),(num418 C k l),v61,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex62 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+2) = v62 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand2,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num86 C k l),(num88 C k l),(num383 C k l),(num384 C k l),(num425 C k l),(num386 C k l),(num89 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num91 C k l),(num390 C k l),(num391 C k l),(num426 C k l),(num393 C k l),(num92 C k l),(num93 C k l),(num94 C k l),(num95 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num96 C k l),(num97 C k l),(num405 C k l),(num98 C k l),(num99 C k l),(num100 C k l),(num101 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num103 C k l),(num409 C k l),(num427 C k l),(num105 C k l),(num428 C k l),(num107 C k l),(num429 C k l),(num108 C k l),(num109 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num111 C k l),(num430 C k l),(num417 C k l),(num112 C k l),(num418 C k l),v62,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex63 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+3) = v63 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand3,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num113 C k l),(num115 C k l),(num383 C k l),(num384 C k l),(num431 C k l),(num386 C k l),(num116 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num118 C k l),(num390 C k l),(num391 C k l),(num432 C k l),(num393 C k l),(num119 C k l),(num120 C k l),(num121 C k l),(num122 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num123 C k l),(num124 C k l),(num405 C k l),(num125 C k l),(num126 C k l),(num127 C k l),(num128 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num130 C k l),(num409 C k l),(num433 C k l),(num132 C k l),(num434 C k l),(num134 C k l),(num435 C k l),(num135 C k l),(num136 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num138 C k l),(num436 C k l),(num417 C k l),(num139 C k l),(num418 C k l),v63,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex64 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+4) = v64 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand4,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num140 C k l),(num142 C k l),(num383 C k l),(num384 C k l),(num437 C k l),(num386 C k l),(num143 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num145 C k l),(num390 C k l),(num391 C k l),(num438 C k l),(num393 C k l),(num146 C k l),(num147 C k l),(num148 C k l),(num149 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num150 C k l),(num151 C k l),(num405 C k l),(num152 C k l),(num153 C k l),(num154 C k l),(num155 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num157 C k l),(num409 C k l),(num439 C k l),(num159 C k l),(num440 C k l),(num161 C k l),(num441 C k l),(num162 C k l),(num163 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num165 C k l),(num442 C k l),(num417 C k l),(num166 C k l),(num418 C k l),v64,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex65 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+5) = v65 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand5,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num167 C k l),(num169 C k l),(num383 C k l),(num384 C k l),(num443 C k l),(num386 C k l),(num170 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num172 C k l),(num390 C k l),(num391 C k l),(num444 C k l),(num393 C k l),(num173 C k l),(num174 C k l),(num175 C k l),(num176 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num177 C k l),(num178 C k l),(num405 C k l),(num179 C k l),(num180 C k l),(num181 C k l),(num182 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num184 C k l),(num409 C k l),(num445 C k l),(num186 C k l),(num446 C k l),(num188 C k l),(num447 C k l),(num189 C k l),(num190 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num192 C k l),(num448 C k l),(num417 C k l),(num193 C k l),(num418 C k l),v65,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]


theorem vertex66 (C : Circuit) (k l : ℕ) : point C (6*(k:ℤ)+6) (6*(l:ℤ)+6) = v66 C k l := by
  classical
  simp only [point,CookLocal.colour,CookLocal.arrow,cand6,cand6,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false, (num381 C k l),(num382 C k l),(num194 C k l),(num196 C k l),(num383 C k l),(num384 C k l),(num449 C k l),(num386 C k l),(num197 C k l),(num387 C k l),(num388 C k l),(num389 C k l),(num199 C k l),(num390 C k l),(num391 C k l),(num450 C k l),(num393 C k l),(num200 C k l),(num201 C k l),(num202 C k l),(num203 C k l),(num394 C k l),(num395 C k l),(num396 C k l),(num397 C k l),(num398 C k l),(num399 C k l),(num400 C k l),(num401 C k l),(num402 C k l),(num403 C k l),(num404 C k l),(num204 C k l),(num205 C k l),(num405 C k l),(num206 C k l),(num207 C k l),(num208 C k l),(num209 C k l),(num406 C k l),(num407 C k l),(num408 C k l),(num211 C k l),(num409 C k l),(num451 C k l),(num213 C k l),(num452 C k l),(num215 C k l),(num453 C k l),(num216 C k l),(num217 C k l),(num413 C k l),(num414 C k l),(num415 C k l),(num219 C k l),(num454 C k l),(num417 C k l),(num220 C k l),(num418 C k l),v66,true_and,and_true,false_and,and_false,true_or,or_true,false_or,if_true,if_false]
  all_goals simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm, and_self, or_self]

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
theorem outputs (C : Circuit) (hC : C.WF) (k : ℕ) : 1 ≤ C.app k ∧ C.app k ≤ 2^C.n := by
  have h (l : List Bool) : l.foldr (fun (b : Bool) (acc : ℕ) => (if b then 1 else 0) + 2*acc) 0 < 2^l.length := by
    induction l with
    | nil => decide
    | cons b l ih => cases b <;> simp only [List.length_cons, pow_succ, List.foldr_cons, Bool.false_eq_true, if_false, if_true, zero_add] <;> omega
  let out := C.eval (nodeBits C.n k)
  have hl : out.length = C.n := by simp [out,Circuit.eval,hC.2.1]
  have hh := h out
  rw [hl] at hh
  unfold Circuit.app nodeOf
  change 1 ≤ 1 + (out.foldr _ 0) ∧ 1 + (out.foldr _ 0) ≤ 2^C.n
  omega
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature00_0 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ l) ↔ False) (e1 : (1 ≤ k) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ ((2^C.n) + 1)) ↔ True) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (k ≤ l) ↔ False) (e6 : (l ≤ 0) ↔ True) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app k)) ↔ True) (e5 : (k < (C.app k)) ↔ True) (e6 : (k ≤ 0) ↔ False) (e7 : (k ≤ 2^C.n) ↔ True) (e8 : (k ≤ l) ↔ True) (e9 : (l = k) ↔ True) (e10 : (l ≤ 0) ↔ False) (e11 : (l ≤ k) ↔ True) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app k)) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (k ≤ l) ↔ False) (e11 : (l < k) ↔ True) (e12 : (l = k) ↔ False) (e13 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (l < k) ↔ False) (e4 : (l = k) ↔ False) (e5 : (l ≤ 0) ↔ False) (e6 : (l ≤ k) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_7 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ True) (e1 : (InColumns C l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k ≤ ((2^C.n) + 1)) ↔ True) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ 0) ↔ True) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ False) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l < k) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (l < k) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l < k) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature00_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 ≤ k) ↔ False) (e2 : (k ≤ 0) ↔ True) (e3 : (l ≤ ((2^C.n) + 1)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  simp only [v00,v10,v01,v11,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover00 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+0) ∨ allowed (v00 C k l) (v10 C k l) (v01 C k l) (v11 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app k)
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : l ≤ k
      · by_cases u3 : l ≤ 0
        · right
          apply signature00_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : k ≤ l
          · by_cases u5 : ((C.app k) + 1) ≤ (C.app (C.app k))
            · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature00_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app k)) ≤ (C.app k) := by omega
              by_cases u6 : ((C.app (C.app k)) + 1) ≤ (C.app k)
              · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature00_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app k) ≤ (C.app (C.app k)) := by omega
                have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature00_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (l + 1) ≤ k := by omega
            by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature00_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature00_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature00_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature00_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        right
        apply signature00_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : l ≤ 0
      · right
        apply signature00_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : 1 ≤ l := by omega
        by_cases u3 : k ≤ (C.app k)
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature00_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature00_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature00_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature00_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature00_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app k) + 1) ≤ k := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature00_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature00_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature00_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature00_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature00_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    right
    apply signature00_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature01_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app k)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (k < (C.app k)) ↔ True) (e6 : (k ≤ 2^C.n) ↔ True) (e7 : (k ≤ l) ↔ True) (e8 : (l = 0) ↔ False) (e9 : (l = k) ↔ True) (e10 : (l ≤ k) ↔ True) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app k)) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k ≤ 0) ↔ False) (e4 : (l < k) ↔ False) (e5 : (l = 0) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) (e8 : (l ≤ k) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_3 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ True) (e1 : (InColumns C k) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ ((2^C.n) + 1)) ↔ True) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app l)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (k ≤ l) ↔ False) (e10 : (l < k) ↔ True) (e11 : (l = 0) ↔ False) (e12 : (l = k) ↔ False) (e13 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ False) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app l)) ↔ True) (e7 : (k ≤ 2^C.n) ↔ True) (e8 : (l < k) ↔ True) (e9 : (l = 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_11 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ True) (e1 : (InColumns C k) ↔ False) (e2 : (InColumns C l) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ ((2^C.n) + 1)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (k ≤ 2^C.n) ↔ True) (e7 : (l = 0) ↔ True) (e8 : (l ≤ 0) ↔ True) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_12 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ True) (e1 : (InColumns C k) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ ((2^C.n) + 1)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l < k) ↔ True) (e11 : (l = 0) ↔ False) (e12 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature01_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 ≤ k) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k ≤ 0) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  simp only [v01,v11,v02,v12,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover01 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+1) ∨ allowed (v01 C k l) (v11 C k l) (v02 C k l) (v12 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app k)
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : k ≤ l
      · by_cases u3 : l ≤ k
        · by_cases u4 : ((C.app k) + 1) ≤ (C.app (C.app k))
          · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature01_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (C.app k)) ≤ (C.app k) := by omega
            by_cases u5 : ((C.app (C.app k)) + 1) ≤ (C.app k)
            · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature01_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app k) ≤ (C.app (C.app k)) := by omega
              have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature01_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ l := by omega
          right
          apply signature01_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · right
          apply signature01_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : ((C.app l) + 1) ≤ (C.app (C.app l))
            · right
              apply signature01_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app l)) ≤ (C.app l) := by omega
              by_cases u6 : ((C.app (C.app l)) + 1) ≤ (C.app l)
              · right
                apply signature01_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ (C.app (C.app l)) := by omega
                right
                apply signature01_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature01_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : k ≤ (C.app k)
      · by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature01_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature01_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature01_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature01_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature01_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
          right
          apply signature01_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : ((C.app k) + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · right
          apply signature01_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature01_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature01_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature01_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature01_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature01_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    right
    apply signature01_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature02_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app k)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (k < (C.app k)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (k ≤ l) ↔ True) (e10 : (l = 0) ↔ False) (e11 : (l ≤ k) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app k)) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ k) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (k ≤ l) ↔ False) (e8 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (InColumns C l) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app l)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (k ≤ l) ↔ False) (e10 : (l < k) ↔ True) (e11 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ True) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C k) ↔ False) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ False) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l < k) ↔ True) (e11 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ 0) ↔ False) (e8 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (InColumns C l) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l < k) ↔ True) (e11 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_18 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_19 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature02_20 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 < (k + 1)) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (InColumns C k) ↔ False) (e4 : (k ≤ 0) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  simp only [v02,v12,v03,v13,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover02 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+2) ∨ allowed (v02 C k l) (v12 C k l) (v03 C k l) (v13 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : k ≤ l
      · by_cases u3 : l ≤ k
        · by_cases u4 : ((C.app k) + 1) ≤ (C.app (C.app k))
          · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature02_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (C.app k)) ≤ (C.app k) := by omega
            by_cases u5 : ((C.app (C.app k)) + 1) ≤ (C.app k)
            · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature02_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app k) ≤ (C.app (C.app k)) := by omega
              have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature02_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ l := by omega
          right
          apply signature02_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 2) ≤ (C.app (k + 1))
          · right
            apply signature02_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ (k + 1) := by omega
            by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature02_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature02_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : ((C.app l) + 1) ≤ (C.app (C.app l))
            · right
              apply signature02_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app l)) ≤ (C.app l) := by omega
              by_cases u6 : ((C.app (C.app l)) + 1) ≤ (C.app l)
              · right
                apply signature02_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ (C.app (C.app l)) := by omega
                right
                apply signature02_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature02_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : k ≤ (C.app k)
      · by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature02_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature02_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature02_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature02_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature02_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature02_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature02_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature02_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature02_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : ((C.app k) + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · right
              apply signature02_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · right
                apply signature02_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                right
                apply signature02_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            right
            apply signature02_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature02_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature02_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature02_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature02_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature02_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
    right
    apply signature02_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature03_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (l = 0) ↔ False) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature03_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ True) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature03_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (k ≤ l) ↔ False) (e4 : (l = 0) ↔ False) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature03_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (k ≤ l) ↔ False) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature03_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature03_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 < (k + 1)) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  simp only [v03,v13,v04,v14,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover03 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+3) ∨ allowed (v03 C k l) (v13 C k l) (v04 C k l) (v14 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : k ≤ l
    · right
      apply signature03_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ k := by omega
      by_cases u2 : (k + 1) ≤ (2^C.n)
      · by_cases u3 : (k + 2) ≤ (C.app (k + 1))
        · by_cases u4 : l ≤ 0
          · right
            apply signature03_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature03_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ (k + 1) := by omega
          by_cases u4 : l ≤ 0
          · by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature03_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature03_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature03_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (2^C.n) ≤ k := by omega
        right
        apply signature03_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
    right
    apply signature03_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature04_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (k ≤ ((2^C.n) + 1)) ↔ True) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v04 C k l) (v14 C k l) (v05 C k l) (v15 C k l) = true := by
  classical
  simp only [v04,v14,v05,v15,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature04_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (k ≤ 0) ↔ False) :
    allowed (v04 C k l) (v14 C k l) (v05 C k l) (v15 C k l) = true := by
  classical
  simp only [v04,v14,v05,v15,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature04_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (k ≤ l) ↔ False) :
    allowed (v04 C k l) (v14 C k l) (v05 C k l) (v15 C k l) = true := by
  classical
  simp only [v04,v14,v05,v15,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature04_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 ≤ k) ↔ False) (e2 : (k ≤ 0) ↔ True) (e3 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v04 C k l) (v14 C k l) (v05 C k l) (v15 C k l) = true := by
  classical
  simp only [v04,v14,v05,v15,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover04 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+4) ∨ allowed (v04 C k l) (v14 C k l) (v05 C k l) (v15 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : k ≤ l
    · by_cases u2 : (2^C.n) ≤ l
      · right
        apply signature04_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ (2^C.n) := by omega
        right
        apply signature04_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ k := by omega
      right
      apply signature04_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    right
    apply signature04_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature05_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (k ≤ ((2^C.n) + 1)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v05 C k l) (v15 C k l) (v06 C k l) (v16 C k l) = true := by
  classical
  simp only [v05,v15,v06,v16,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature05_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ False) :
    allowed (v05 C k l) (v15 C k l) (v06 C k l) (v16 C k l) = true := by
  classical
  simp only [v05,v15,v06,v16,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature05_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (k ≤ l) ↔ False) :
    allowed (v05 C k l) (v15 C k l) (v06 C k l) (v16 C k l) = true := by
  classical
  simp only [v05,v15,v06,v16,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature05_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 ≤ k) ↔ False) (e2 : (k ≤ 0) ↔ True) (e3 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v05 C k l) (v15 C k l) (v06 C k l) (v16 C k l) = true := by
  classical
  simp only [v05,v15,v06,v16,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover05 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+5) ∨ allowed (v05 C k l) (v15 C k l) (v06 C k l) (v16 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature05_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      by_cases u2 : k ≤ l
      · right
        apply signature05_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        right
        apply signature05_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    right
    apply signature05_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature10_0 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ l) ↔ False) (e1 : (1 ≤ k) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (k ≤ l) ↔ False) (e5 : (l ≤ 0) ↔ True) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app k)) ↔ True) (e5 : (k < (C.app k)) ↔ True) (e6 : (k ≤ 0) ↔ False) (e7 : (k ≤ 2^C.n) ↔ True) (e8 : (k ≤ l) ↔ True) (e9 : (l = k) ↔ True) (e10 : (l ≤ 0) ↔ False) (e11 : (l ≤ k) ↔ True) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app k)) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C l) ↔ True) (e6 : (k < (C.app l)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l < k) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (l < k) ↔ False) (e4 : (l = k) ↔ False) (e5 : (l ≤ 0) ↔ False) (e6 : (l ≤ k) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_7 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ True) (e1 : (InColumns C l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ 0) ↔ True) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (C.app l)) ↔ True) (e4 : (InColumns C l) ↔ True) (e5 : (k < (C.app k)) ↔ False) (e6 : (k < (C.app l)) ↔ True) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l < k) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (l < k) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k < (C.app k)) ↔ False) (e3 : (k < (C.app l)) ↔ False) (e4 : (k ≤ 0) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (1 ≤ k) ↔ False) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (k ≤ 0) ↔ True) (e4 : (l ≤ ((2^C.n) + 1)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ 0) ↔ True) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature10_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ True) (e4 : (l ≤ ((2^C.n) + 1)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ 0) ↔ False) :
    allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  simp only [v10,v20,v11,v21,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover10 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+0) ∨ allowed (v10 C k l) (v20 C k l) (v11 C k l) (v21 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app k)
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : l ≤ k
      · by_cases u3 : l ≤ 0
        · right
          apply signature10_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : k ≤ l
          · by_cases u5 : ((C.app k) + 1) ≤ (C.app (C.app k))
            · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature10_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app k)) ≤ (C.app k) := by omega
              by_cases u6 : ((C.app (C.app k)) + 1) ≤ (C.app k)
              · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature10_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app k) ≤ (C.app (C.app k)) := by omega
                have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature10_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (l + 1) ≤ k := by omega
            by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature10_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature10_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature10_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature10_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        right
        apply signature10_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : l ≤ 0
      · right
        apply signature10_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : 1 ≤ l := by omega
        by_cases u3 : k ≤ (C.app k)
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature10_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature10_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature10_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature10_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf3_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature10_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app k) + 1) ≤ k := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature10_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature10_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature10_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature10_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature10_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : l ≤ 0
    · have cf2_1 : C.app l = C.app k := congrArg C.app (by omega)
      have cf4_3 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
      right
      apply signature10_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature10_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature11_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app k)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (k < (C.app k)) ↔ True) (e7 : (k ≤ 2^C.n) ↔ True) (e8 : (k ≤ l) ↔ True) (e9 : (l = 0) ↔ False) (e10 : (l = k) ↔ True) (e11 : (l ≤ k) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app k)) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C k) ↔ True) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l < k) ↔ True) (e10 : (l = 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k ≤ 0) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l = k) ↔ False) (e9 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l = k) ↔ False) (e9 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_6 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (k ≤ l) ↔ False) (e8 : (l = 0) ↔ True) (e9 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (k ≤ l) ↔ False) (e9 : (l = 0) ↔ True) (e10 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l < k) ↔ True) (e10 : (l = 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_12 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : (1 ≤ k) ↔ True) (e2 : (InColumns C k) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (k ≤ 2^C.n) ↔ True) (e7 : (l = 0) ↔ True) (e8 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_13 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C k) ↔ False) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (k ≤ 2^C.n) ↔ True) (e9 : (l = 0) ↔ True) (e10 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ (2^C.n)) ↔ True) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (l = 0) ↔ True) (e11 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k < (C.app k)) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_18 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : (1 ≤ k) ↔ True) (e2 : (InColumns C k) ↔ True) (e3 : (InColumns C l) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_19 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (1 ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l = 0) ↔ True) (e9 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_20 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ (2^C.n)) ↔ True) (e9 : (l = 0) ↔ True) (e10 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_21 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (k ≤ 0) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) (e9 : (l ≤ 0) ↔ True) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature11_22 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (k ≤ 0) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ 0) ↔ False) :
    allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  simp only [v11,v21,v12,v22,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover11 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+1) ∨ allowed (v11 C k l) (v21 C k l) (v12 C k l) (v22 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : 1 ≤ l
      · by_cases u3 : k ≤ l
        · by_cases u4 : l ≤ k
          · by_cases u5 : ((C.app k) + 1) ≤ (C.app (C.app k))
            · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature11_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app k)) ≤ (C.app k) := by omega
              by_cases u6 : ((C.app (C.app k)) + 1) ≤ (C.app k)
              · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature11_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app k) ≤ (C.app (C.app k)) := by omega
                have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature11_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ l := by omega
            right
            apply signature11_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ k := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : ((C.app l) + 1) ≤ (C.app (C.app l))
            · right
              apply signature11_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app l)) ≤ (C.app l) := by omega
              by_cases u6 : ((C.app (C.app l)) + 1) ≤ (C.app l)
              · right
                apply signature11_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ (C.app (C.app l)) := by omega
                right
                apply signature11_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature11_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : l ≤ 0 := by omega
        by_cases u3 : (k + 1) ≤ (C.app (k + 1))
        · by_cases u4 : (C.app (k + 1)) ≤ (k + 1)
          · right
            apply signature11_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ (C.app (k + 1)) := by omega
            right
            apply signature11_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ k := by omega
          right
          apply signature11_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : k ≤ (C.app k)
      · by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature11_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature11_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature11_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature11_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature11_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          by_cases u4 : (2^C.n) ≤ k
          · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature11_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (2^C.n) := by omega
            by_cases u5 : (k + 1) ≤ (C.app (k + 1))
            · by_cases u6 : (C.app (k + 1)) ≤ (k + 1)
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature11_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 2) ≤ (C.app (k + 1)) := by omega
                have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature11_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ k := by omega
              have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature11_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : ((C.app k) + 1) ≤ k := by omega
        by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature11_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature11_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature11_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature11_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature11_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          by_cases u4 : (2^C.n) ≤ k
          · right
            apply signature11_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (2^C.n) := by omega
            by_cases u5 : (k + 1) ≤ (C.app (k + 1))
            · by_cases u6 : (C.app (k + 1)) ≤ (k + 1)
              · right
                apply signature11_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 2) ≤ (C.app (k + 1)) := by omega
                right
                apply signature11_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ k := by omega
              right
              apply signature11_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : l ≤ 0
    · have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
      right
      apply signature11_21 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      right
      apply signature11_22 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature12_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (InColumns C (C.app k)) ↔ True) (e6 : (InColumns C k) ↔ True) (e7 : (k < (C.app k)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (k ≤ l) ↔ True) (e11 : (l = 0) ↔ False) (e12 : (l ≤ k) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app k)) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C k) ↔ True) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k ≤ 0) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ k) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ True) (e3 : (1 ≤ (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ l) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 < (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k ≤ 0) ↔ False) (e8 : (k ≤ l) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app l)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (k ≤ l) ↔ False) (e11 : (l < k) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k ≤ 0) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ True) (e3 : (1 ≤ (k + 1)) ↔ True) (e4 : (1 ≤ k) ↔ True) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (InColumns C k) ↔ False) (e7 : (InColumns C l) ↔ False) (e8 : (k < (C.app k)) ↔ False) (e9 : (k ≤ 0) ↔ False) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 < (k + 1)) ↔ True) (e4 : (1 ≤ k) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InColumns C k) ↔ False) (e7 : (InColumns C l) ↔ False) (e8 : (k < (C.app k)) ↔ False) (e9 : (k ≤ 0) ↔ False) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C k) ↔ False) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ (2^C.n)) ↔ True) (e9 : (k ≤ 0) ↔ False) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ False) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app k)) ↔ False) (e8 : (k < (C.app l)) ↔ True) (e9 : (k ≤ 0) ↔ False) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l < k) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ True) (e3 : (1 ≤ (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ 0) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 < (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k < (C.app k)) ↔ False) (e8 : (k ≤ 0) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (k ≤ 0) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_18 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C k) ↔ True) (e6 : (InColumns C l) ↔ True) (e7 : (k < (C.app k)) ↔ False) (e8 : (k < (C.app l)) ↔ True) (e9 : (k ≤ 0) ↔ False) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l < k) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_19 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C k) ↔ True) (e5 : (k < (C.app k)) ↔ False) (e6 : (k ≤ 0) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_20 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C k) ↔ True) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_21 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C k) ↔ True) (e3 : (k < (C.app k)) ↔ False) (e4 : (k < (C.app l)) ↔ False) (e5 : (k ≤ 0) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature12_22 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 < (k + 1)) ↔ False) (e4 : (1 ≤ k) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InColumns C k) ↔ False) (e7 : (k ≤ 0) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  simp only [v12,v22,v13,v23,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover12 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+2) ∨ allowed (v12 C k l) (v22 C k l) (v13 C k l) (v23 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (C.app k)
    · by_cases u2 : k ≤ l
      · by_cases u3 : l ≤ k
        · by_cases u4 : ((C.app k) + 1) ≤ (C.app (C.app k))
          · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature12_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (C.app k)) ≤ (C.app k) := by omega
            by_cases u5 : ((C.app (C.app k)) + 1) ≤ (C.app k)
            · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature12_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app k) ≤ (C.app (C.app k)) := by omega
              have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature12_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ l := by omega
          right
          apply signature12_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 1) ≤ (C.app (k + 1))
          · by_cases u5 : (C.app (k + 1)) ≤ (k + 1)
            · right
              apply signature12_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 2) ≤ (C.app (k + 1)) := by omega
              right
              apply signature12_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ k := by omega
            right
            apply signature12_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : ((C.app l) + 1) ≤ (C.app (C.app l))
            · right
              apply signature12_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app l)) ≤ (C.app l) := by omega
              by_cases u6 : ((C.app (C.app l)) + 1) ≤ (C.app l)
              · right
                apply signature12_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ (C.app (C.app l)) := by omega
                right
                apply signature12_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature12_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app k) ≤ k := by omega
      by_cases u2 : k ≤ (C.app k)
      · by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 1) ≤ (C.app (k + 1))
            · by_cases u6 : (C.app (k + 1)) ≤ (k + 1)
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature12_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 2) ≤ (C.app (k + 1)) := by omega
                have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature12_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ k := by omega
              have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature12_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature12_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                right
                apply signature12_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature12_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature12_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
              right
              apply signature12_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
            right
            apply signature12_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : ((C.app k) + 1) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 1) ≤ (C.app (k + 1))
            · by_cases u6 : (C.app (k + 1)) ≤ (k + 1)
              · right
                apply signature12_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 2) ≤ (C.app (k + 1)) := by omega
                right
                apply signature12_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ k := by omega
              right
              apply signature12_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            right
            apply signature12_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : (l + 1) ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature12_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature12_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature12_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : k ≤ l := by omega
              right
              apply signature12_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature12_21 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
    right
    apply signature12_22 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature13_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (l = 0) ↔ False) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature13_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (k ≤ 0) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ True) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature13_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (k ≤ l) ↔ False) (e4 : (l = 0) ↔ False) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature13_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (k ≤ l) ↔ False) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature13_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ 0) ↔ False) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature13_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 < (k + 1)) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (k ≤ 0) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  simp only [v13,v23,v14,v24,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover13 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+3) ∨ allowed (v13 C k l) (v23 C k l) (v14 C k l) (v24 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : k ≤ l
    · right
      apply signature13_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ k := by omega
      by_cases u2 : (k + 1) ≤ (2^C.n)
      · by_cases u3 : (k + 2) ≤ (C.app (k + 1))
        · by_cases u4 : l ≤ 0
          · right
            apply signature13_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature13_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ (k + 1) := by omega
          by_cases u4 : l ≤ 0
          · by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature13_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature13_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature13_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (2^C.n) ≤ k := by omega
        right
        apply signature13_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
    right
    apply signature13_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature14_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (k ≤ 0) ↔ False) (e7 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  simp only [v14,v24,v15,v25,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature14_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (k ≤ 0) ↔ False) :
    allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  simp only [v14,v24,v15,v25,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature14_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (k ≤ 0) ↔ False) (e4 : (k ≤ l) ↔ False) :
    allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  simp only [v14,v24,v15,v25,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature14_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (1 ≤ k) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (k ≤ 0) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  simp only [v14,v24,v15,v25,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature14_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (k ≤ 0) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  simp only [v14,v24,v15,v25,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover14 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+4) ∨ allowed (v14 C k l) (v24 C k l) (v15 C k l) (v25 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : k ≤ l
    · by_cases u2 : (2^C.n) ≤ l
      · right
        apply signature14_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ (2^C.n) := by omega
        right
        apply signature14_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ k := by omega
      right
      apply signature14_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature14_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      right
      apply signature14_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature15_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  simp only [v15,v25,v16,v26,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature15_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ False) :
    allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  simp only [v15,v25,v16,v26,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature15_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (k ≤ 0) ↔ False) (e3 : (k ≤ l) ↔ False) :
    allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  simp only [v15,v25,v16,v26,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature15_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : (1 ≤ k) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (k ≤ 0) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  simp only [v15,v25,v16,v26,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature15_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (k ≤ 0) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  simp only [v15,v25,v16,v26,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover15 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+5) ∨ allowed (v15 C k l) (v25 C k l) (v16 C k l) (v26 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature15_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      by_cases u2 : k ≤ l
      · right
        apply signature15_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        right
        apply signature15_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature15_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      right
      apply signature15_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature20_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ (C.app l)) ↔ True) (e3 : ((k + 1) ≤ l) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (C.app k)) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ True) (e9 : (k < (C.app k)) ↔ True) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (k ≤ l) ↔ True) (e12 : (l < (k + 1)) ↔ True) (e13 : (l = k) ↔ True) (e14 : (l ≤ (k + 1)) ↔ True) (e15 : (l ≤ 0) ↔ False) (e16 : (l ≤ 2^C.n) ↔ True) (e17 : (l ≤ k) ↔ True) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ (C.app l)) ↔ True) (e3 : ((k + 1) ≤ l) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ True) (e8 : (InColumns C l) ↔ True) (e9 : (k < (C.app l)) ↔ True) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l < (k + 1)) ↔ True) (e12 : (l < k) ↔ True) (e13 : (l ≤ (k + 1)) ↔ True) (e14 : (l ≤ 0) ↔ False) (e15 : (l ≤ 2^C.n) ↔ True) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ False) (e4 : ((k + 1) ≤ l) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (k < (C.app l)) ↔ False) (e8 : (k ≤ l) ↔ False) (e9 : (l = k) ↔ False) (e10 : (l ≤ (k + 1)) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : ((k + 1) ≤ l) ↔ False) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app k)) ↔ True) (e8 : (InColumns C (C.app l)) ↔ True) (e9 : (InColumns C (k + 1)) ↔ False) (e10 : (InColumns C l) ↔ True) (e11 : (k < (C.app k)) ↔ True) (e12 : (k ≤ 2^C.n) ↔ True) (e13 : (k ≤ l) ↔ True) (e14 : (l < (k + 1)) ↔ True) (e15 : (l = k) ↔ True) (e16 : (l ≤ 0) ↔ False) (e17 : (l ≤ k) ↔ True) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : ((k + 1) ≤ l) ↔ False) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ False) (e9 : (InColumns C l) ↔ True) (e10 : (k < (C.app l)) ↔ True) (e11 : (k ≤ 2^C.n) ↔ True) (e12 : (l < (k + 1)) ↔ True) (e13 : (l < k) ↔ True) (e14 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : ((k + 1) ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (C.app k)) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app k)) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k ≤ l) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (k < (C.app l)) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l < (k + 1)) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (l < (k + 1)) ↔ False) (e3 : (l < k) ↔ False) (e4 : (l = k) ↔ False) (e5 : (l ≤ (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) (e7 : (l ≤ k) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k < (C.app l)) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) (e10 : (l ≤ k) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (l = k) ↔ False) (e5 : (l ≤ 0) ↔ False) (e6 : (l ≤ k) ↔ False) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_18 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ l) ↔ False) (e1 : (1 ≤ l) ↔ False) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (k ≤ l) ↔ False) (e5 : (l ≤ 0) ↔ True) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature20_19 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ k) ↔ False) (e1 : (1 ≤ l) ↔ False) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ 0) ↔ True) :
    allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  simp only [v20,v30,v21,v31,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover20 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+0) ∨ allowed (v20 C k l) (v30 C k l) (v21 C k l) (v31 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ l
  · by_cases u1 : l ≤ k
    · by_cases u2 : (l + 1) ≤ (C.app l)
      · by_cases u3 : ((C.app l) + 1) ≤ (C.app (C.app l))
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · by_cases u6 : (k + 1) ≤ (C.app l)
              · by_cases u7 : k ≤ l
                · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature20_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (l + 1) ≤ k := by omega
                  right
                  apply signature20_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ k := by omega
                right
                apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (k + 1) ≤ (C.app l)
              · by_cases u7 : (C.app (k + 1)) ≤ k
                · by_cases u8 : k ≤ l
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature20_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (l + 1) ≤ k := by omega
                    right
                    apply signature20_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (k + 1) ≤ (C.app (k + 1)) := by omega
                  by_cases u8 : k ≤ l
                  · by_cases u9 : (k + 2) ≤ (C.app l)
                    · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature20_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app l) ≤ (k + 1) := by omega
                      have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
                      have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                      have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
                      exfalso
                      omega
                  · have u8 : (l + 1) ≤ k := by omega
                    by_cases u9 : (k + 2) ≤ (C.app l)
                    · right
                      apply signature20_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app l) ≤ (k + 1) := by omega
                      have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                      exfalso
                      omega
              · have u6 : (C.app l) ≤ k := by omega
                by_cases u7 : (C.app (k + 1)) ≤ k
                · right
                  apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (k + 1) ≤ (C.app (k + 1)) := by omega
                  right
                  apply signature20_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            right
            apply signature20_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (C.app l)) ≤ (C.app l) := by omega
          by_cases u4 : ((C.app (C.app l)) + 1) ≤ (C.app l)
          · by_cases u5 : (k + 1) ≤ (2^C.n)
            · by_cases u6 : (k + 2) ≤ (C.app (k + 1))
              · by_cases u7 : (k + 1) ≤ (C.app l)
                · by_cases u8 : k ≤ l
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature20_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (l + 1) ≤ k := by omega
                    right
                    apply signature20_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ k := by omega
                  right
                  apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (k + 1)) ≤ (k + 1) := by omega
                by_cases u7 : (k + 1) ≤ (C.app l)
                · by_cases u8 : (C.app (k + 1)) ≤ k
                  · by_cases u9 : k ≤ l
                    · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature20_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (l + 1) ≤ k := by omega
                      right
                      apply signature20_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    by_cases u9 : k ≤ l
                    · by_cases u10 : (k + 2) ≤ (C.app l)
                      · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                        have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                        right
                        apply signature20_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app l) ≤ (k + 1) := by omega
                        have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
                        have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                        have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
                        exfalso
                        omega
                    · have u9 : (l + 1) ≤ k := by omega
                      by_cases u10 : (k + 2) ≤ (C.app l)
                      · right
                        apply signature20_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app l) ≤ (k + 1) := by omega
                        have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                        exfalso
                        omega
                · have u7 : (C.app l) ≤ k := by omega
                  by_cases u8 : (C.app (k + 1)) ≤ k
                  · right
                    apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    right
                    apply signature20_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (2^C.n) ≤ k := by omega
              right
              apply signature20_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (C.app (C.app l)) := by omega
            by_cases u5 : (k + 1) ≤ (2^C.n)
            · by_cases u6 : k ≤ l
              · by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature20_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (C.app (k + 1)) ≤ k
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature20_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature20_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (l + 1) ≤ k := by omega
                by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · right
                  apply signature20_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (C.app (k + 1)) ≤ k
                  · right
                    apply signature20_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    right
                    apply signature20_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (2^C.n) ≤ k := by omega
              right
              apply signature20_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app l) ≤ l := by omega
        by_cases u3 : (k + 1) ≤ (2^C.n)
        · by_cases u4 : k ≤ l
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature20_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature20_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature20_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (l + 1) ≤ k := by omega
            by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · right
              apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · right
                apply signature20_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                right
                apply signature20_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (2^C.n) ≤ k := by omega
          right
          apply signature20_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (k + 1) ≤ l := by omega
      by_cases u2 : (k + 2) ≤ (C.app (k + 1))
      · by_cases u3 : l ≤ (k + 1)
        · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature20_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          right
          apply signature20_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ (k + 1) := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature20_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf5_2 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
            have cf5_3 : C.app (C.app l) = C.app l := congrArg C.app (by omega)
            right
            apply signature20_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          right
          apply signature20_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : l ≤ 0 := by omega
    by_cases u1 : 1 ≤ k
    · right
      apply signature20_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : k ≤ 0 := by omega
      have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
      right
      apply signature20_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature21_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ True) (e4 : (1 ≤ k) ↔ True) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (C.app k)) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ True) (e9 : (k < (C.app k)) ↔ True) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (k ≤ l) ↔ True) (e12 : (l < (k + 1)) ↔ True) (e13 : (l = k) ↔ True) (e14 : (l ≤ (k + 1)) ↔ True) (e15 : (l ≤ 2^C.n) ↔ True) (e16 : (l ≤ k) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app k)) ↔ True) (e8 : (InColumns C (C.app l)) ↔ True) (e9 : (InColumns C (k + 1)) ↔ False) (e10 : (InColumns C l) ↔ True) (e11 : (k < (C.app k)) ↔ True) (e12 : (k ≤ 2^C.n) ↔ True) (e13 : (k ≤ l) ↔ True) (e14 : (l < (k + 1)) ↔ True) (e15 : (l = 0) ↔ False) (e16 : (l = k) ↔ True) (e17 : (l ≤ k) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ True) (e4 : (1 ≤ k) ↔ True) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ True) (e8 : (InColumns C l) ↔ True) (e9 : (k < (C.app l)) ↔ True) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l < (k + 1)) ↔ True) (e12 : (l < k) ↔ True) (e13 : (l ≤ (k + 1)) ↔ True) (e14 : (l ≤ 2^C.n) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ False) (e9 : (InColumns C l) ↔ True) (e10 : (k < (C.app l)) ↔ True) (e11 : (k ≤ 2^C.n) ↔ True) (e12 : (l < (k + 1)) ↔ True) (e13 : (l < k) ↔ True) (e14 : (l = 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : ((k + 1) ≤ (C.app l)) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (k < (C.app l)) ↔ False) (e8 : (k ≤ l) ↔ False) (e9 : (l = k) ↔ False) (e10 : (l ≤ (k + 1)) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l = k) ↔ False) (e9 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app k)) ↔ False) (e5 : (InColumns C (C.app l)) ↔ False) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app k)) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k ≤ l) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : ((k + 1) ≤ (C.app l)) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (k < (C.app k)) ↔ False) (e8 : (k < (C.app l)) ↔ False) (e9 : (l ≤ (k + 1)) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (k < (C.app l)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l < (k + 1)) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = k) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) (e10 : (l ≤ k) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l < (k + 1)) ↔ False) (e5 : (l < k) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : ((k + 1) ≤ (C.app l)) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (k < (C.app l)) ↔ False) (e8 : (l = k) ↔ False) (e9 : (l ≤ (k + 1)) ↔ True) (e10 : (l ≤ 0) ↔ False) (e11 : (l ≤ k) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C l) ↔ False) (e5 : (l = 0) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ 0) ↔ False) (e8 : (l ≤ k) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_18 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (l < (k + 1)) ↔ False) (e4 : (l < k) ↔ False) (e5 : (l = 0) ↔ False) (e6 : (l = k) ↔ False) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_19 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_20 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_21 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (k ≤ l) ↔ False) (e8 : (l ≤ 0) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature21_22 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (1 ≤ l) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l ≤ 0) ↔ True) :
    allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  simp only [v21,v31,v22,v32,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover21 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+1) ∨ allowed (v21 C k l) (v31 C k l) (v22 C k l) (v32 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ l
  · by_cases u1 : l ≤ k
    · by_cases u2 : (l + 1) ≤ (C.app l)
      · by_cases u3 : ((C.app l) + 1) ≤ (C.app (C.app l))
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : k ≤ l
            · by_cases u6 : (k + 1) ≤ (C.app (k + 1))
              · by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature21_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (k + 2) ≤ (C.app l)
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature21_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (k + 1) := by omega
                    have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
                    have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                    have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
                    exfalso
                    omega
              · have u6 : (C.app (k + 1)) ≤ k := by omega
                have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature21_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (l + 1) ≤ k := by omega
              by_cases u6 : (k + 1) ≤ (C.app (k + 1))
              · by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · right
                  apply signature21_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (k + 2) ≤ (C.app l)
                  · right
                    apply signature21_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (k + 1) := by omega
                    have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                    exfalso
                    omega
              · have u6 : (C.app (k + 1)) ≤ k := by omega
                right
                apply signature21_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            by_cases u5 : (k + 1) ≤ (2^C.n)
            · by_cases u6 : (k + 2) ≤ (C.app (k + 1))
              · right
                apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (k + 1)) ≤ (k + 1) := by omega
                by_cases u7 : (C.app (k + 1)) ≤ k
                · right
                  apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (k + 1) ≤ (C.app (k + 1)) := by omega
                  right
                  apply signature21_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (2^C.n) ≤ k := by omega
              right
              apply signature21_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (C.app l)) ≤ (C.app l) := by omega
          by_cases u4 : ((C.app (C.app l)) + 1) ≤ (C.app l)
          · by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : k ≤ l
              · by_cases u7 : (k + 1) ≤ (C.app (k + 1))
                · by_cases u8 : (k + 2) ≤ (C.app (k + 1))
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature21_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app (k + 1)) ≤ (k + 1) := by omega
                    by_cases u9 : (k + 2) ≤ (C.app l)
                    · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature21_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app l) ≤ (k + 1) := by omega
                      have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
                      have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                      have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
                      exfalso
                      omega
                · have u7 : (C.app (k + 1)) ≤ k := by omega
                  have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature21_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (l + 1) ≤ k := by omega
                by_cases u7 : (k + 1) ≤ (C.app (k + 1))
                · by_cases u8 : (k + 2) ≤ (C.app (k + 1))
                  · right
                    apply signature21_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app (k + 1)) ≤ (k + 1) := by omega
                    by_cases u9 : (k + 2) ≤ (C.app l)
                    · right
                      apply signature21_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app l) ≤ (k + 1) := by omega
                      have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                      exfalso
                      omega
                · have u7 : (C.app (k + 1)) ≤ k := by omega
                  right
                  apply signature21_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              by_cases u6 : (k + 1) ≤ (2^C.n)
              · by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · right
                  apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (C.app (k + 1)) ≤ k
                  · right
                    apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    right
                    apply signature21_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (2^C.n) ≤ k := by omega
                right
                apply signature21_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (C.app (C.app l)) := by omega
            by_cases u5 : k ≤ l
            · by_cases u6 : (k + 2) ≤ (C.app (k + 1))
              · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature21_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (k + 1)) ≤ (k + 1) := by omega
                by_cases u7 : (C.app (k + 1)) ≤ k
                · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature21_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (k + 1) ≤ (C.app (k + 1)) := by omega
                  have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature21_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (l + 1) ≤ k := by omega
              by_cases u6 : (k + 1) ≤ (2^C.n)
              · by_cases u7 : (k + 2) ≤ (C.app (k + 1))
                · right
                  apply signature21_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (k + 1)) ≤ (k + 1) := by omega
                  by_cases u8 : (C.app (k + 1)) ≤ k
                  · right
                    apply signature21_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (k + 1) ≤ (C.app (k + 1)) := by omega
                    right
                    apply signature21_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (2^C.n) ≤ k := by omega
                right
                apply signature21_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app l) ≤ l := by omega
        by_cases u3 : k ≤ l
        · by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature21_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature21_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature21_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature21_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ k := by omega
          by_cases u4 : (k + 1) ≤ (2^C.n)
          · by_cases u5 : (k + 2) ≤ (C.app (k + 1))
            · right
              apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (k + 1) := by omega
              by_cases u6 : (C.app (k + 1)) ≤ k
              · right
                apply signature21_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                right
                apply signature21_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (2^C.n) ≤ k := by omega
            right
            apply signature21_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (k + 1) ≤ l := by omega
      by_cases u2 : (k + 2) ≤ (C.app (k + 1))
      · by_cases u3 : l ≤ (k + 1)
        · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature21_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          right
          apply signature21_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ (k + 1) := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature21_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf5_2 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
            have cf5_3 : C.app (C.app l) = C.app l := congrArg C.app (by omega)
            right
            apply signature21_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          right
          apply signature21_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : l ≤ 0 := by omega
    by_cases u1 : (2^C.n) ≤ k
    · right
      apply signature21_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (k + 1) ≤ (2^C.n) := by omega
      by_cases u2 : (k + 1) ≤ (C.app (k + 1))
      · by_cases u3 : (C.app (k + 1)) ≤ (k + 1)
        · by_cases u4 : 1 ≤ k
          · right
            apply signature21_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : k ≤ 0 := by omega
            have uf0_2 : C.app 1 = C.app (k + 1) := congrArg C.app (by omega)
            have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
            have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
            exfalso
            omega
        · have u3 : (k + 2) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ k
          · right
            apply signature21_21 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : k ≤ 0 := by omega
            have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
            have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature21_22 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ k := by omega
        right
        apply signature21_21 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature22_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : ((l + 1) ≤ k) ↔ False) (e6 : (1 ≤ (k + 1)) ↔ True) (e7 : (1 ≤ k) ↔ True) (e8 : (InColumns C (C.app k)) ↔ True) (e9 : (InColumns C (C.app l)) ↔ True) (e10 : (InColumns C (k + 1)) ↔ False) (e11 : (InColumns C l) ↔ True) (e12 : (k < (C.app k)) ↔ True) (e13 : (k ≤ 2^C.n) ↔ True) (e14 : (k ≤ l) ↔ True) (e15 : (l < (k + 1)) ↔ True) (e16 : (l = 0) ↔ False) (e17 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app k)) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app k)) ↔ False) (e6 : (k < (C.app l)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ False) (e9 : (InColumns C l) ↔ True) (e10 : (k < (C.app l)) ↔ True) (e11 : (k ≤ 2^C.n) ↔ True) (e12 : (k ≤ l) ↔ False) (e13 : (l < (k + 1)) ↔ True) (e14 : (l < k) ↔ True) (e15 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ k) ↔ True) (e7 : (InColumns C (C.app l)) ↔ True) (e8 : (InColumns C (k + 1)) ↔ False) (e9 : (InColumns C l) ↔ True) (e10 : (k < (C.app k)) ↔ False) (e11 : (k < (C.app l)) ↔ True) (e12 : (k ≤ 2^C.n) ↔ True) (e13 : (l < (k + 1)) ↔ True) (e14 : (l < k) ↔ True) (e15 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k ≤ l) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ True) (e3 : (1 ≤ (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l = 0) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ k) ↔ True) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (C.app k)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ True) (e8 : (k < (C.app k)) ↔ True) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (k ≤ l) ↔ True) (e11 : (l ≤ (k + 1)) ↔ True) (e12 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app k)) ↔ False) (e5 : (InColumns C (C.app l)) ↔ False) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (k < (C.app k)) ↔ False) (e6 : (k < (C.app l)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (C.app l)) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (InColumns C l) ↔ True) (e8 : (k < (C.app k)) ↔ False) (e9 : (k < (C.app l)) ↔ True) (e10 : (k ≤ 2^C.n) ↔ True) (e11 : (l < k) ↔ True) (e12 : (l ≤ (k + 1)) ↔ True) (e13 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k < (C.app k)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ True) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (C.app l)) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (InColumns C l) ↔ True) (e8 : (k < (C.app l)) ↔ True) (e9 : (k ≤ 2^C.n) ↔ True) (e10 : (k ≤ l) ↔ False) (e11 : (l < k) ↔ True) (e12 : (l ≤ (k + 1)) ↔ True) (e13 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k ≤ l) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (k < (C.app l)) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_16 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ l) ↔ False) (e7 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_17 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (1 ≤ l) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InColumns C l) ↔ False) (e7 : (l ≤ k) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_18 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l < k) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_19 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l < (k + 1)) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ k) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_20 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l < k) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ k) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_21 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (k < (C.app l)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_22 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C l) ↔ False) (e6 : (k < (C.app k)) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l = 0) ↔ True) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature22_23 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k < (C.app l)) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  simp only [v22,v32,v23,v33,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover22 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+2) ∨ allowed (v22 C k l) (v32 C k l) (v23 C k l) (v33 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng l
  have ⟨lo4,hi4⟩ := rng (C.app k)
  have ⟨lo5,hi5⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 1) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ (k + 1)
        · by_cases u4 : 1 ≤ k
          · by_cases u5 : 1 ≤ l
            · by_cases u6 : k ≤ l
              · by_cases u7 : (k + 1) ≤ (C.app k)
                · by_cases u8 : (k + 2) ≤ (C.app l)
                  · by_cases u9 : ((C.app k) + 1) ≤ (C.app (C.app k))
                    · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature22_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app (C.app k)) ≤ (C.app k) := by omega
                      by_cases u10 : ((C.app (C.app k)) + 1) ≤ (C.app k)
                      · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                        have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                        right
                        apply signature22_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app k) ≤ (C.app (C.app k)) := by omega
                        have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                        have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                        right
                        apply signature22_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (k + 1) := by omega
                    have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf4_2 : C.app (C.app k) = C.app (k + 1) := congrArg C.app (by omega)
                    have cf5_2 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature22_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app k) ≤ k := by omega
                  have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature22_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (l + 1) ≤ k := by omega
                by_cases u7 : (l + 1) ≤ (C.app l)
                · by_cases u8 : ((C.app l) + 1) ≤ (C.app (C.app l))
                  · by_cases u9 : k ≤ (C.app k)
                    · by_cases u10 : (k + 1) ≤ (C.app l)
                      · by_cases u11 : (k + 2) ≤ (C.app l)
                        · right
                          apply signature22_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                        · have u11 : (C.app l) ≤ (k + 1) := by omega
                          have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                          exfalso
                          omega
                      · have u10 : (C.app l) ≤ k := by omega
                        right
                        apply signature22_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : ((C.app k) + 1) ≤ k := by omega
                      by_cases u10 : (k + 1) ≤ (C.app l)
                      · by_cases u11 : (k + 2) ≤ (C.app l)
                        · right
                          apply signature22_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                        · have u11 : (C.app l) ≤ (k + 1) := by omega
                          have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                          exfalso
                          omega
                      · have u10 : (C.app l) ≤ k := by omega
                        right
                        apply signature22_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app (C.app l)) ≤ (C.app l) := by omega
                    by_cases u9 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                    · by_cases u10 : k ≤ (C.app k)
                      · by_cases u11 : (k + 1) ≤ (C.app l)
                        · by_cases u12 : (k + 2) ≤ (C.app l)
                          · right
                            apply signature22_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                          · have u12 : (C.app l) ≤ (k + 1) := by omega
                            have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                            exfalso
                            omega
                        · have u11 : (C.app l) ≤ k := by omega
                          right
                          apply signature22_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : ((C.app k) + 1) ≤ k := by omega
                        by_cases u11 : (k + 1) ≤ (C.app l)
                        · by_cases u12 : (k + 2) ≤ (C.app l)
                          · right
                            apply signature22_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                          · have u12 : (C.app l) ≤ (k + 1) := by omega
                            have uf2_5 : C.app (k + 1) = C.app (C.app l) := congrArg C.app (by omega)
                            exfalso
                            omega
                        · have u11 : (C.app l) ≤ k := by omega
                          right
                          apply signature22_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app l) ≤ (C.app (C.app l)) := by omega
                      right
                      apply signature22_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ l := by omega
                  right
                  apply signature22_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : l ≤ 0 := by omega
              right
              apply signature22_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : k ≤ 0 := by omega
            have uf0_2 : C.app 1 = C.app (k + 1) := congrArg C.app (by omega)
            have uf1_3 : C.app k = C.app l := congrArg C.app (by omega)
            have uf4_5 : C.app (C.app k) = C.app (C.app l) := congrArg C.app (by omega)
            exfalso
            omega
        · have u3 : (k + 2) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ k
          · by_cases u5 : 1 ≤ l
            · by_cases u6 : k ≤ l
              · by_cases u7 : (k + 1) ≤ (C.app k)
                · by_cases u8 : ((C.app k) + 1) ≤ (C.app (C.app k))
                  · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                    have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                    right
                    apply signature22_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app (C.app k)) ≤ (C.app k) := by omega
                    by_cases u9 : ((C.app (C.app k)) + 1) ≤ (C.app k)
                    · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature22_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app k) ≤ (C.app (C.app k)) := by omega
                      have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                      have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                      right
                      apply signature22_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app k) ≤ k := by omega
                  have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature22_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (l + 1) ≤ k := by omega
                by_cases u7 : k ≤ (C.app k)
                · by_cases u8 : (k + 1) ≤ (C.app l)
                  · by_cases u9 : (C.app k) ≤ k
                    · by_cases u10 : ((C.app l) + 1) ≤ (C.app (C.app l))
                      · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                        right
                        apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app (C.app l)) ≤ (C.app l) := by omega
                        by_cases u11 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                        · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                          right
                          apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                        · have u11 : (C.app l) ≤ (C.app (C.app l)) := by omega
                          have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                          right
                          apply signature22_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (k + 1) ≤ (C.app k) := by omega
                      by_cases u10 : ((C.app l) + 1) ≤ (C.app (C.app l))
                      · right
                        apply signature22_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app (C.app l)) ≤ (C.app l) := by omega
                        by_cases u11 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                        · right
                          apply signature22_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                        · have u11 : (C.app l) ≤ (C.app (C.app l)) := by omega
                          right
                          apply signature22_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ k := by omega
                    right
                    apply signature22_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : ((C.app k) + 1) ≤ k := by omega
                  by_cases u8 : (k + 1) ≤ (C.app l)
                  · by_cases u9 : ((C.app l) + 1) ≤ (C.app (C.app l))
                    · right
                      apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                    · have u9 : (C.app (C.app l)) ≤ (C.app l) := by omega
                      by_cases u10 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                      · right
                        apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                      · have u10 : (C.app l) ≤ (C.app (C.app l)) := by omega
                        right
                        apply signature22_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ k := by omega
                    right
                    apply signature22_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : l ≤ 0 := by omega
              right
              apply signature22_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : k ≤ 0 := by omega
            have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
            have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
            have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
            right
            apply signature22_17 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (k + 2) ≤ (C.app (k + 1))
        · by_cases u4 : l ≤ (k + 1)
          · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature22_18 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature22_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ (k + 1) := by omega
          right
          apply signature22_20 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ k := by omega
      by_cases u2 : 1 ≤ l
      · by_cases u3 : k ≤ l
        · by_cases u4 : l ≤ k
          · by_cases u5 : (k + 1) ≤ (C.app k)
            · by_cases u6 : ((C.app k) + 1) ≤ (C.app (C.app k))
              · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                right
                apply signature22_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app k)) ≤ (C.app k) := by omega
                by_cases u7 : ((C.app (C.app k)) + 1) ≤ (C.app k)
                · have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature22_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app k) ≤ (C.app (C.app k)) := by omega
                  have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
                  have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
                  right
                  apply signature22_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app k) ≤ k := by omega
              have cf3_1 : C.app l = C.app k := congrArg C.app (by omega)
              have cf5_4 : C.app (C.app l) = C.app (C.app k) := congrArg C.app (by omega)
              right
              apply signature22_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ l := by omega
            by_cases u5 : l ≤ (k + 1)
            · have cf3_2 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature22_21 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 2) ≤ l := by omega
              right
              apply signature22_19 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ k := by omega
          by_cases u4 : k ≤ (C.app k)
          · by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : (C.app k) ≤ k
              · by_cases u7 : ((C.app l) + 1) ≤ (C.app (C.app l))
                · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                  right
                  apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (C.app l)) ≤ (C.app l) := by omega
                  by_cases u8 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                  · have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                    right
                    apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (C.app (C.app l)) := by omega
                    have cf4_1 : C.app (C.app k) = C.app k := congrArg C.app (by omega)
                    right
                    apply signature22_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app k) := by omega
                by_cases u7 : ((C.app l) + 1) ≤ (C.app (C.app l))
                · right
                  apply signature22_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (C.app l)) ≤ (C.app l) := by omega
                  by_cases u8 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                  · right
                    apply signature22_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (C.app (C.app l)) := by omega
                    right
                    apply signature22_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature22_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app k) + 1) ≤ k := by omega
            by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature22_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature22_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature22_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : l ≤ 0 := by omega
        right
        apply signature22_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature22_22 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature22_23 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature23_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (k ≤ l) ↔ False) (e4 : (l ≤ k) ↔ True) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ l) ↔ False) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k < (C.app k)) ↔ False) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature23_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  simp only [v23,v33,v24,v34,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover23 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+3) ∨ allowed (v23 C k l) (v33 C k l) (v24 C k l) (v34 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (k + 1) ≤ (2^C.n)
    · by_cases u2 : k ≤ l
      · by_cases u3 : (k + 2) ≤ (C.app (k + 1))
        · by_cases u4 : l ≤ k
          · right
            apply signature23_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ l := by omega
            right
            apply signature23_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ (k + 1) := by omega
          by_cases u4 : l ≤ k
          · by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature23_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature23_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ l := by omega
            right
            apply signature23_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ k := by omega
        by_cases u3 : (k + 2) ≤ (C.app (k + 1))
        · right
          apply signature23_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ (k + 1) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature23_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature23_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ k := by omega
      right
      apply signature23_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : l ≤ k
    · have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      right
      apply signature23_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (k + 1) ≤ l := by omega
      have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      right
      apply signature23_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature24_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ k) ↔ True) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (l ≤ k) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (k ≤ l) ↔ False) (e5 : (l ≤ k) ↔ True) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ l) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k < (C.app k)) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (1 ≤ k) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ k) ↔ True) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature24_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (1 ≤ k) ↔ False) (e4 : (l ≤ k) ↔ False) :
    allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  simp only [v24,v34,v25,v35,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover24 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+4) ∨ allowed (v24 C k l) (v34 C k l) (v25 C k l) (v35 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng (C.app k)
  by_cases u0 : 1 ≤ k
  · by_cases u1 : (2^C.n) ≤ l
    · by_cases u2 : (k + 1) ≤ (2^C.n)
      · right
        apply signature24_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (2^C.n) ≤ k := by omega
        right
        apply signature24_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      by_cases u2 : (k + 1) ≤ (2^C.n)
      · by_cases u3 : k ≤ l
        · by_cases u4 : (k + 2) ≤ (C.app (k + 1))
          · by_cases u5 : l ≤ k
            · right
              apply signature24_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              right
              apply signature24_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ (k + 1) := by omega
            by_cases u5 : l ≤ k
            · by_cases u6 : (C.app (k + 1)) ≤ k
              · right
                apply signature24_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                right
                apply signature24_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              right
              apply signature24_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ k := by omega
          by_cases u4 : (k + 2) ≤ (C.app (k + 1))
          · right
            apply signature24_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ (k + 1) := by omega
            by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature24_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature24_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (2^C.n) ≤ k := by omega
        right
        apply signature24_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : k ≤ 0 := by omega
    by_cases u1 : (2^C.n) ≤ l
    · have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
      right
      apply signature24_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      by_cases u2 : l ≤ k
      · have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
        right
        apply signature24_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
        right
        apply signature24_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature25_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) (e5 : (l ≤ k) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k < (C.app k)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (k ≤ l) ↔ False) (e4 : (l ≤ k) ↔ True) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ l) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k < (C.app k)) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature25_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (1 ≤ k) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  simp only [v25,v35,v26,v36,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover25 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+5) ∨ allowed (v25 C k l) (v35 C k l) (v26 C k l) (v36 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng k
  have ⟨lo2,hi2⟩ := rng (k + 1)
  have ⟨lo3,hi3⟩ := rng (C.app k)
  by_cases u0 : (2^C.n) ≤ l
  · by_cases u1 : (k + 1) ≤ (2^C.n)
    · right
      apply signature25_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ k := by omega
      right
      apply signature25_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (l + 1) ≤ (2^C.n) := by omega
    by_cases u1 : 1 ≤ k
    · by_cases u2 : (k + 1) ≤ (2^C.n)
      · by_cases u3 : k ≤ l
        · by_cases u4 : (k + 2) ≤ (C.app (k + 1))
          · by_cases u5 : l ≤ k
            · right
              apply signature25_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              right
              apply signature25_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ (k + 1) := by omega
            by_cases u5 : l ≤ k
            · by_cases u6 : (C.app (k + 1)) ≤ k
              · right
                apply signature25_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ (C.app (k + 1)) := by omega
                right
                apply signature25_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              right
              apply signature25_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ k := by omega
          by_cases u4 : (k + 2) ≤ (C.app (k + 1))
          · right
            apply signature25_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (k + 1)) ≤ (k + 1) := by omega
            by_cases u5 : (C.app (k + 1)) ≤ k
            · right
              apply signature25_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature25_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (2^C.n) ≤ k := by omega
        right
        apply signature25_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : k ≤ 0 := by omega
      by_cases u2 : l ≤ k
      · have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
        right
        apply signature25_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        have cf2_0 : C.app (k + 1) = C.app 1 := congrArg C.app (by omega)
        right
        apply signature25_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature30_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ (C.app l)) ↔ True) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l < (k + 1)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ 2^C.n) ↔ True) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ (k + 1)) ↔ True) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l < (k + 1)) ↔ False) (e5 : (l ≤ (k + 1)) ↔ True) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 2) ≤ l) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ True) (e4 : (l < (k + 1)) ↔ False) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (k + 1)) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (k = (2^C.n)) ↔ False) (e4 : (l < (k + 1)) ↔ False) (e5 : (l ≤ (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : (1 ≤ (k + 1)) ↔ True) (e5 : (InColumns C (C.app l)) ↔ True) (e6 : (InColumns C (k + 1)) ↔ False) (e7 : (InColumns C l) ↔ True) (e8 : (InSolutions C (k + 1)) ↔ False) (e9 : (k = (2^C.n)) ↔ False) (e10 : (l < (k + 1)) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (C.app l)) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ 0) ↔ False) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature30_11 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ False) (e1 : (InColumns C l) ↔ False) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (l ≤ 0) ↔ True) :
    allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  simp only [v30,v40,v31,v41,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover30 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+0) ∨ allowed (v30 C k l) (v40 C k l) (v31 C k l) (v41 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ l
  · by_cases u1 : (k + 1) ≤ (2^C.n)
    · by_cases u2 : (k + 2) ≤ (C.app (k + 1))
      · by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (k + 1) ≤ (C.app l)
          · by_cases u5 : l ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature30_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature30_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature30_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature30_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ k := by omega
            right
            apply signature30_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature30_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature30_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature30_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ (k + 1) := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : l ≤ (k + 1)
          · by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : l ≤ k
              · by_cases u7 : ((C.app l) + 1) ≤ (C.app (C.app l))
                · right
                  apply signature30_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (C.app l)) ≤ (C.app l) := by omega
                  by_cases u8 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                  · right
                    apply signature30_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (C.app (C.app l)) := by omega
                    right
                    apply signature30_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ l := by omega
                have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                have cf3_2 : C.app (C.app (k + 1)) = C.app l := congrArg C.app (by omega)
                have cf4_1 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_2 : C.app (C.app l) = C.app l := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                exfalso
                omega
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature30_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature30_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : (k + 2) ≤ (C.app l)
          · by_cases u5 : l ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature30_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature30_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature30_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature30_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (k + 1) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature30_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ k := by omega
      right
      apply signature30_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : l ≤ 0 := by omega
    right
    apply signature30_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature31_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ (C.app l)) ↔ True) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (C.app l)) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (l < (k + 1)) ↔ True) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 2^C.n) ↔ True) (e10 : (l ≤ k) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ 0) ↔ False) (e8 : (l ≤ k) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : ((k + 1) ≤ (C.app l)) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l = (k + 1)) ↔ True) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l < (k + 1)) ↔ False) (e8 : (l ≤ (k + 1)) ↔ True) (e9 : (l ≤ 0) ↔ False) (e10 : (l ≤ k) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = (k + 1)) ↔ False) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (2^C.n)) ↔ True) (e10 : (l ≤ (k + 1)) ↔ False) (e11 : (l ≤ 0) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (k + 1)) ↔ False) (e9 : (l ≤ 0) ↔ False) (e10 : (l ≤ k) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l = 0) ↔ True) (e8 : (l ≤ 0) ↔ True) (e9 : (l ≤ k) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (k = (2^C.n)) ↔ False) (e11 : (l < (k + 1)) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_12 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : ((k + 1) ≤ (C.app l)) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ True) (e7 : (InSolutions C (k + 1)) ↔ True) (e8 : (l = (k + 1)) ↔ True) (e9 : (l ≤ (k + 1)) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_14 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l = 0) ↔ True) (e6 : (l ≤ 0) ↔ True) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature31_15 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (2^C.n)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  simp only [v31,v41,v32,v42,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover31 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+1) ∨ allowed (v31 C k l) (v41 C k l) (v32 C k l) (v42 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 1) ≤ (C.app (k + 1))
    · by_cases u2 : (k + 2) ≤ (C.app (k + 1))
      · by_cases u3 : 1 ≤ l
        · by_cases u4 : l ≤ (k + 1)
          · by_cases u5 : l ≤ k
            · by_cases u6 : (k + 1) ≤ (C.app l)
              · by_cases u7 : ((C.app l) + 1) ≤ (C.app (C.app l))
                · right
                  apply signature31_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (C.app l)) ≤ (C.app l) := by omega
                  by_cases u8 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                  · right
                    apply signature31_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (C.app (C.app l)) := by omega
                    right
                    apply signature31_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app l) ≤ k := by omega
                right
                apply signature31_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              by_cases u6 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
              · by_cases u7 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
                · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                  have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                  right
                  apply signature31_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
                  have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                  have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                  right
                  apply signature31_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
                have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                right
                apply signature31_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ l := by omega
            by_cases u5 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
            · by_cases u6 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
              · right
                apply signature31_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
                right
                apply signature31_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
              right
              apply signature31_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          right
          apply signature31_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ (k + 1) := by omega
        by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 2) ≤ (C.app l)
          · by_cases u5 : l ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature31_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature31_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature31_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature31_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (k + 1) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature31_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature31_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ k := by omega
      by_cases u2 : 1 ≤ l
      · by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : l ≤ k
          · by_cases u5 : (k + 1) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · right
                apply signature31_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · right
                  apply signature31_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  right
                  apply signature31_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ k := by omega
              right
              apply signature31_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ l := by omega
            have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature31_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          right
          apply signature31_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : l ≤ 0 := by omega
        right
        apply signature31_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature31_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature31_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature32_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ (k + 1)) ↔ True) (e6 : (l ≤ k) ↔ True) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (l = 0) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((k + 2) ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l < (k + 1)) ↔ False) (e8 : (l = (k + 1)) ↔ False) (e9 : (l = 0) ↔ False) (e10 : (l ≤ (2^C.n)) ↔ True) (e11 : (l ≤ (k + 1)) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (k + 1)) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (k = (2^C.n)) ↔ False) (e11 : (l < (k + 1)) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ True) (e3 : (1 ≤ (k + 1)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InColumns C l) ↔ False) (e6 : (InSolutions C (k + 1)) ↔ False) (e7 : (k = (2^C.n)) ↔ False) (e8 : (l = 0) ↔ True) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l = 0) ↔ True) (e9 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature32_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  simp only [v32,v42,v33,v43,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover32 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+2) ∨ allowed (v32 C k l) (v42 C k l) (v33 C k l) (v43 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · by_cases u3 : 1 ≤ l
        · right
          apply signature32_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          right
          apply signature32_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              left
              refine ⟨l,3,?_,by decide,by decide,by omega,by omega⟩
              unfold InSolutions
              omega
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature32_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature32_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature32_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature32_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature32_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : 1 ≤ l
          · right
            apply signature32_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            right
            apply signature32_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ l
          · by_cases u5 : (k + 2) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature32_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature32_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature32_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ (k + 1) := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature32_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature32_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : l ≤ (k + 1)
          · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            left
            refine ⟨l,3,?_,by decide,by decide,by omega,by omega⟩
            unfold InSolutions
            omega
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature32_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature32_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature32_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature32_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature33_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (l ≤ k) ↔ True) :
    allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  simp only [v33,v43,v34,v44,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature33_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) (e5 : (l ≤ k) ↔ False) :
    allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  simp only [v33,v43,v34,v44,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature33_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (k = (2^C.n)) ↔ False) (e4 : (l ≤ k) ↔ False) :
    allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  simp only [v33,v43,v34,v44,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature33_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) :
    allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  simp only [v33,v43,v34,v44,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature33_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k = (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  simp only [v33,v43,v34,v44,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover33 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+3) ∨ allowed (v33 C k l) (v43 C k l) (v34 C k l) (v44 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature33_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature33_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature33_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature33_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature33_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature33_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature33_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature33_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    right
    apply signature33_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature34_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ k) ↔ False) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ k) ↔ False) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((l + 1) ≤ (2^C.n)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ k) ↔ False) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (l ≤ k) ↔ False) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature34_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ (2^C.n)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  simp only [v34,v44,v35,v45,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover34 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+4) ∨ allowed (v34 C k l) (v44 C k l) (v35 C k l) (v45 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature34_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature34_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature34_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature34_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature34_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature34_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature34_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature34_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature34_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature34_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature34_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature34_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature34_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature34_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      right
      apply signature34_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature35_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (l ≤ k) ↔ True) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (l ≤ (2^C.n)) ↔ True) (e4 : (l ≤ k) ↔ False) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ True) (e3 : ((l + 1) ≤ (2^C.n)) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l ≤ k) ↔ False) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (k = (2^C.n)) ↔ False) (e4 : (l ≤ k) ↔ False) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature35_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((l + 1) ≤ (2^C.n)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ True) :
    allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  simp only [v35,v45,v36,v46,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover35 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+5) ∨ allowed (v35 C k l) (v45 C k l) (v36 C k l) (v46 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature35_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · right
          apply signature35_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature35_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature35_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature35_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature35_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature35_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · right
          apply signature35_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature35_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature35_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (2^C.n) ≤ l
    · right
      apply signature35_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (l + 1) ≤ (2^C.n) := by omega
      right
      apply signature35_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature40_0 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ True) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (l ≤ (k + 1)) ↔ True) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ (k + 1)) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (k = (2^C.n)) ↔ False) (e11 : (l < (k + 1)) ↔ True) (e12 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) (e9 : (l ≤ 0) ↔ False) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature40_8 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ False) (e1 : (InColumns C l) ↔ False) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (l ≤ 0) ↔ True) :
    allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  simp only [v40,v50,v41,v51,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover40 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+0) ∨ allowed (v40 C k l) (v50 C k l) (v41 C k l) (v51 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : 1 ≤ l
  · by_cases u1 : (k + 1) ≤ (2^C.n)
    · by_cases u2 : (k + 2) ≤ (C.app (k + 1))
      · by_cases u3 : l ≤ (k + 1)
        · right
          apply signature40_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature40_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature40_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature40_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ (k + 1) := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature40_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            by_cases u5 : (k + 2) ≤ (C.app l)
            · by_cases u6 : l ≤ k
              · by_cases u7 : ((C.app l) + 1) ≤ (C.app (C.app l))
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature40_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app (C.app l)) ≤ (C.app l) := by omega
                  by_cases u8 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                  · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                    right
                    apply signature40_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                  · have u8 : (C.app l) ≤ (C.app (C.app l)) := by omega
                    have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                    right
                    apply signature40_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (k + 1) ≤ l := by omega
                have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                have cf3_2 : C.app (C.app (k + 1)) = C.app l := congrArg C.app (by omega)
                have cf4_1 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_2 : C.app (C.app l) = C.app l := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                exfalso
                omega
            · have u5 : (C.app l) ≤ (k + 1) := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature40_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature40_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature40_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ k := by omega
      right
      apply signature40_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : l ≤ 0 := by omega
    right
    apply signature40_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature41_0 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ True) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (InSolutions C (k + 1)) ↔ True) (e3 : (l = (k + 1)) ↔ True) (e4 : (l ≤ (k + 1)) ↔ True) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_2 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ True) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (l ≤ (k + 1)) ↔ True) (e3 : (l ≤ k) ↔ True) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_3 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ False) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l = 0) ↔ True) (e5 : (l ≤ 0) ↔ True) (e6 : (l ≤ k) ↔ True) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = (k + 1)) ↔ False) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (2^C.n)) ↔ True) (e10 : (l ≤ (k + 1)) ↔ False) (e11 : (l ≤ 0) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (k + 1)) ↔ False) (e9 : (l ≤ 0) ↔ False) (e10 : (l ≤ k) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (k = (2^C.n)) ↔ False) (e11 : (l < (k + 1)) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_9 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ True) (e1 : (1 ≤ (k + 1)) ↔ True) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C l) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_12 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ (2^C.n)) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l = 0) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ 0) ↔ True) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature41_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ (2^C.n)) ↔ False) (e4 : ((k + 1) ≤ 2^C.n) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ False) (e7 : (InSolutions C (k + 1)) ↔ False) (e8 : (k = (2^C.n)) ↔ True) (e9 : (k ≤ (2^C.n)) ↔ True) (e10 : (l = 0) ↔ False) (e11 : (l ≤ (2^C.n)) ↔ True) (e12 : (l ≤ 0) ↔ False) :
    allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  simp only [v41,v51,v42,v52,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover41 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+1) ∨ allowed (v41 C k l) (v51 C k l) (v42 C k l) (v52 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ (k + 1)
      · by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 1) ≤ l
          · by_cases u5 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
            · by_cases u6 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
              · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                right
                apply signature41_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
                have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                right
                apply signature41_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature41_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ k := by omega
            right
            apply signature41_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          right
          apply signature41_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 2) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature41_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature41_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature41_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : 1 ≤ l
          · right
            apply signature41_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            right
            apply signature41_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ l
          · by_cases u5 : (k + 2) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature41_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature41_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature41_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ (k + 1) := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature41_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature41_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature41_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            have cf3_2 : C.app (C.app (k + 1)) = C.app l := congrArg C.app (by omega)
            have cf4_1 : C.app (C.app l) = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_2 : C.app (C.app l) = C.app l := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature41_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature41_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature41_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature41_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature41_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature42_0 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ True) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (l ≤ (k + 1)) ↔ True) (e3 : (l ≤ k) ↔ True) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_1 (C : Circuit) (k l : ℕ) (e0 : (1 ≤ l) ↔ False) (e1 : (InColumns C (k + 1)) ↔ True) (e2 : (InColumns C l) ↔ False) (e3 : (l = 0) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((k + 2) ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l < (k + 1)) ↔ False) (e8 : (l = (k + 1)) ↔ False) (e9 : (l = 0) ↔ False) (e10 : (l ≤ (2^C.n)) ↔ True) (e11 : (l ≤ (k + 1)) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) (e8 : (l ≤ (k + 1)) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (k = (2^C.n)) ↔ False) (e11 : (l < (k + 1)) ↔ True) (e12 : (l = 0) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : (1 ≤ (k + 1)) ↔ True) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (InColumns C l) ↔ False) (e7 : (InSolutions C (k + 1)) ↔ False) (e8 : (k = (2^C.n)) ↔ False) (e9 : (l = 0) ↔ True) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = 0) ↔ False) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ (2^C.n)) ↔ False) (e4 : ((k + 1) ≤ 2^C.n) ↔ False) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (InSolutions C (k + 1)) ↔ False) (e7 : (k = (2^C.n)) ↔ True) (e8 : (k ≤ (2^C.n)) ↔ True) (e9 : (l = 0) ↔ True) (e10 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature42_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((k + 1) ≤ (2^C.n)) ↔ False) (e4 : ((k + 1) ≤ 2^C.n) ↔ False) (e5 : (1 ≤ l) ↔ True) (e6 : (InColumns C (k + 1)) ↔ False) (e7 : (InSolutions C (k + 1)) ↔ False) (e8 : (k = (2^C.n)) ↔ True) (e9 : (k ≤ (2^C.n)) ↔ True) (e10 : (l = 0) ↔ False) (e11 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  simp only [v42,v52,v43,v53,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover42 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+2) ∨ allowed (v42 C k l) (v52 C k l) (v43 C k l) (v53 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · by_cases u3 : 1 ≤ l
        · right
          apply signature42_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          right
          apply signature42_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              left
              refine ⟨l,2,?_,by decide,by decide,by omega,by omega⟩
              unfold InSolutions
              omega
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature42_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature42_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature42_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature42_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature42_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : 1 ≤ l
          · right
            apply signature42_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            right
            apply signature42_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ l
          · by_cases u5 : (k + 2) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature42_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature42_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature42_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ (k + 1) := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature42_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature42_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : l ≤ (k + 1)
          · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            left
            refine ⟨l,2,?_,by decide,by decide,by omega,by omega⟩
            unfold InSolutions
            omega
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature42_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature42_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature42_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature42_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature43_0 (C : Circuit) (k l : ℕ) (e0 : (InColumns C (k + 1)) ↔ True) (e1 : (l ≤ k) ↔ True) :
    allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  simp only [v43,v53,v44,v54,e0,e1,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature43_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  simp only [v43,v53,v44,v54,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature43_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (l ≤ k) ↔ False) :
    allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  simp only [v43,v53,v44,v54,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature43_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) :
    allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  simp only [v43,v53,v44,v54,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature43_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ True) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  simp only [v43,v53,v44,v54,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover43 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+3) ∨ allowed (v43 C k l) (v53 C k l) (v44 C k l) (v54 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature43_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature43_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature43_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature43_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature43_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature43_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature43_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature43_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    right
    apply signature43_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature44_0 (C : Circuit) (k l : ℕ) (e0 : (InColumns C (k + 1)) ↔ True) (e1 : (l ≤ k) ↔ True) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ True) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ False) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : ((l + 1) ≤ (2^C.n)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) (e6 : (l ≤ k) ↔ False) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ False) (e3 : ((2^C.n) ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ False) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((2^C.n) ≤ l) ↔ False) (e4 : ((l + 1) ≤ (2^C.n)) ↔ True) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature44_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : (((2^C.n) + 1) ≤ l) ↔ False) (e2 : ((2^C.n) ≤ k) ↔ True) (e3 : ((2^C.n) ≤ l) ↔ True) (e4 : ((l + 1) ≤ (2^C.n)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (k = (2^C.n)) ↔ True) (e7 : (k ≤ (2^C.n)) ↔ True) (e8 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  simp only [v44,v54,v45,v55,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover44 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+4) ∨ allowed (v44 C k l) (v54 C k l) (v45 C k l) (v55 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature44_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature44_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature44_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature44_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature44_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature44_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature44_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature44_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature44_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature44_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature44_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature44_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature44_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (l + 1) ≤ (2^C.n)
    · right
      apply signature44_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ l := by omega
      right
      apply signature44_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature45_0 (C : Circuit) (k l : ℕ) (e0 : (InColumns C (k + 1)) ↔ True) (e1 : (l ≤ k) ↔ True) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) (e5 : (l ≤ k) ↔ False) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((l + 1) ≤ (2^C.n)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k = (2^C.n)) ↔ False) (e5 : (l ≤ k) ↔ False) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ False) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ True) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((l + 1) ≤ (2^C.n)) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k = (2^C.n)) ↔ True) (e6 : (k ≤ (2^C.n)) ↔ True) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature45_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((l + 1) ≤ (2^C.n)) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  simp only [v45,v55,v46,v56,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover45 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+5) ∨ allowed (v45 C k l) (v55 C k l) (v46 C k l) (v56 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature45_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · right
          apply signature45_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature45_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature45_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature45_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature45_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature45_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · right
          apply signature45_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature45_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature45_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (l + 1) ≤ (2^C.n)
    · right
      apply signature45_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ l := by omega
      right
      apply signature45_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature50_0 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ l) ↔ False) (e1 : ((k + 2) ≤ l) ↔ False) (e2 : (1 ≤ l) ↔ False) (e3 : (InColumns C l) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ 0) ↔ True) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : ((k + 2) ≤ l) ↔ False) (e6 : (1 ≤ (k + 1)) ↔ True) (e7 : (1 ≤ l) ↔ True) (e8 : (InColumns C (C.app (k + 1))) ↔ True) (e9 : (InColumns C (k + 1)) ↔ True) (e10 : (l = (k + 1)) ↔ True) (e11 : (l ≤ (k + 1)) ↔ True) (e12 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (C.app (k + 1))) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : ((k + 2) ≤ l) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (l = (k + 1)) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 2) ≤ l) ↔ True) (e3 : (InColumns C (C.app (k + 1))) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (l < (k + 1)) ↔ False) (e4 : (l = (k + 1)) ↔ False) (e5 : (l ≤ (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (l < (k + 1)) ↔ True) (e11 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ (k + 1)) ↔ True) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l < (k + 1)) ↔ False) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_12 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) < (C.app (k + 1))) ↔ False) (e1 : (1 ≤ l) ↔ False) (e2 : (InColumns C l) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ 0) ↔ True) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_13 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ 2^C.n) ↔ False) (e1 : (InColumns C (k + 1)) ↔ False) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (l ≤ 0) ↔ True) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature50_14 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ 0) ↔ False) :
    allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  simp only [v50,v60,v51,v61,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover50 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+0) ∨ allowed (v50 C k l) (v60 C k l) (v51 C k l) (v61 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ (k + 1)
      · by_cases u3 : l ≤ 0
        · right
          apply signature50_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : (k + 1) ≤ l
          · by_cases u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1)))
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature50_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1)) := by omega
              by_cases u6 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1))
              · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                right
                apply signature50_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1))) := by omega
                have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
                have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
                right
                apply signature50_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ k := by omega
            right
            apply signature50_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 2) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature50_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature50_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature50_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : 1 ≤ l
      · by_cases u3 : (k + 1) ≤ (C.app (k + 1))
        · by_cases u4 : (k + 2) ≤ (C.app l)
          · by_cases u5 : l ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature50_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature50_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature50_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature50_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (k + 1) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature50_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (C.app (k + 1)) ≤ k := by omega
          by_cases u4 : l ≤ (k + 1)
          · right
            apply signature50_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature50_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : l ≤ 0 := by omega
        right
        apply signature50_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature50_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature50_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature51_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ l) ↔ True) (e7 : (InColumns C (C.app (k + 1))) ↔ True) (e8 : (InColumns C (k + 1)) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (l = (k + 1)) ↔ True) (e11 : (l = 0) ↔ False) (e12 : (l ≤ (k + 1)) ↔ True) (e13 : (l ≤ k) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (1 ≤ l) ↔ True) (e3 : (InColumns C (C.app (k + 1))) ↔ False) (e4 : (InColumns C (C.app l)) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l = (k + 1)) ↔ True) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (k + 1)) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_2 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) ≤ l) ↔ False) (e1 : (1 ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (InColumns C l) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l = 0) ↔ True) (e6 : (l ≤ 0) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l = (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ (k + 1)) ↔ True) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 2) ≤ l) ↔ True) (e3 : (InColumns C (C.app (k + 1))) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = (k + 1)) ↔ False) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (2^C.n)) ↔ True) (e10 : (l ≤ (k + 1)) ↔ False) (e11 : (l ≤ 0) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (l < (k + 1)) ↔ False) (e5 : (l = (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ (k + 1)) ↔ False) (e8 : (l ≤ 0) ↔ False) (e9 : (l ≤ k) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app l)) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : (1 ≤ (k + 1)) ↔ True) (e5 : (InColumns C (C.app l)) ↔ True) (e6 : (InColumns C (k + 1)) ↔ False) (e7 : (InColumns C l) ↔ True) (e8 : (InSolutions C (k + 1)) ↔ False) (e9 : (l < (k + 1)) ↔ True) (e10 : (l = 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) (e7 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_10 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) < (C.app (k + 1))) ↔ False) (e1 : ((k + 1) ≤ 2^C.n) ↔ True) (e2 : (1 ≤ (k + 1)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InColumns C l) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l = 0) ↔ True) (e8 : (l ≤ 0) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_11 (C : Circuit) (k l : ℕ) (e0 : ((k + 1) < (C.app (k + 1))) ↔ False) (e1 : (1 ≤ l) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (InColumns C l) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l = 0) ↔ True) (e6 : (l ≤ 0) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (1 ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l = (k + 1)) ↔ True) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (k + 1)) ↔ True) (e10 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_13 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l = 0) ↔ False) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ 0) ↔ False) (e8 : (l ≤ k) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_14 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l < (k + 1)) ↔ False) (e7 : (l = (k + 1)) ↔ False) (e8 : (l = 0) ↔ False) (e9 : (l ≤ (2^C.n)) ↔ True) (e10 : (l ≤ (k + 1)) ↔ False) (e11 : (l ≤ 0) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_15 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ (2^C.n)) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) (e7 : (l ≤ 0) ↔ True) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature51_16 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ (2^C.n)) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ 0) ↔ False) :
    allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  simp only [v51,v61,v52,v62,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover51 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+1) ∨ allowed (v51 C k l) (v61 C k l) (v52 C k l) (v62 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ (k + 1)
      · by_cases u3 : (k + 1) ≤ l
        · by_cases u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1)))
          · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature51_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1)) := by omega
            by_cases u5 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1))
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature51_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1))) := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature51_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ k := by omega
          by_cases u4 : l ≤ 0
          · right
            apply signature51_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature51_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 2) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature51_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature51_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature51_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : (k + 1) ≤ (C.app (k + 1))
      · by_cases u3 : 1 ≤ l
        · by_cases u4 : (k + 2) ≤ (C.app l)
          · by_cases u5 : l ≤ k
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature51_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature51_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature51_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (k + 1) ≤ l := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature51_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (C.app l) ≤ (k + 1) := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature51_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : l ≤ 0 := by omega
          have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature51_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (C.app (k + 1)) ≤ k := by omega
        by_cases u3 : l ≤ 0
        · right
          apply signature51_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          by_cases u4 : l ≤ (k + 1)
          · by_cases u5 : (k + 1) ≤ l
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature51_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : l ≤ k := by omega
              right
              apply signature51_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature51_14 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : l ≤ 0
    · right
      apply signature51_15 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : 1 ≤ l := by omega
      right
      apply signature51_16 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature52_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (l = 0) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l = 0) ↔ False) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ True) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (1 ≤ l) ↔ True) (e7 : (InColumns C (C.app (k + 1))) ↔ True) (e8 : (InColumns C (k + 1)) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (l = 0) ↔ False) (e11 : (l ≤ (k + 1)) ↔ True) (e12 : (l ≤ k) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ True) (e3 : ((k + 2) ≤ l) ↔ True) (e4 : (InColumns C (C.app (k + 1))) ↔ False) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l < (k + 1)) ↔ False) (e8 : (l = (k + 1)) ↔ False) (e9 : (l = 0) ↔ False) (e10 : (l ≤ (2^C.n)) ↔ True) (e11 : (l ≤ (k + 1)) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (InColumns C (k + 1)) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (l < (k + 1)) ↔ False) (e5 : (l = 0) ↔ False) (e6 : (l ≤ (k + 1)) ↔ False) (e7 : (l ≤ k) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (1 ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (InColumns C l) ↔ False) (e6 : (l = 0) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (1 ≤ l) ↔ True) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l = 0) ↔ False) (e6 : (l ≤ (k + 1)) ↔ True) (e7 : (l ≤ k) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ True) (e4 : ((k + 1) ≤ 2^C.n) ↔ True) (e5 : (1 ≤ (k + 1)) ↔ True) (e6 : (InColumns C (C.app l)) ↔ True) (e7 : (InColumns C (k + 1)) ↔ False) (e8 : (InColumns C l) ↔ True) (e9 : (InSolutions C (k + 1)) ↔ False) (e10 : (l < (k + 1)) ↔ True) (e11 : (l = 0) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) < (C.app l)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_10 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) ≤ 2^C.n) ↔ True) (e4 : (1 ≤ (k + 1)) ↔ True) (e5 : (InColumns C (k + 1)) ↔ False) (e6 : (InColumns C l) ↔ False) (e7 : (InSolutions C (k + 1)) ↔ False) (e8 : (l = 0) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_11 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((k + 2) ≤ l) ↔ True) (e5 : (InColumns C (k + 1)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l < (k + 1)) ↔ False) (e8 : (l = (k + 1)) ↔ False) (e9 : (l = 0) ↔ False) (e10 : (l ≤ (2^C.n)) ↔ True) (e11 : (l ≤ (k + 1)) ↔ False) (e12 : (l ≤ k) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_12 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (l < (k + 1)) ↔ False) (e6 : (l = 0) ↔ False) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature52_13 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ (2^C.n)) ↔ False) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  simp only [v52,v62,v53,v63,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover52 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+2) ∨ allowed (v52 C k l) (v62 C k l) (v53 C k l) (v63 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng l
  have ⟨lo3,hi3⟩ := rng (C.app (k + 1))
  have ⟨lo4,hi4⟩ := rng (C.app l)
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · by_cases u3 : l ≤ 0
        · right
          apply signature52_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : 1 ≤ l := by omega
          right
          apply signature52_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : l ≤ (k + 1)
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              left
              refine ⟨l,1,?_,by decide,by decide,by omega,by omega⟩
              unfold InSolutions
              omega
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
              have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
              right
              apply signature52_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            right
            apply signature52_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 2) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature52_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature52_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature52_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : l ≤ 0
          · right
            apply signature52_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : 1 ≤ l := by omega
            right
            apply signature52_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          by_cases u4 : 1 ≤ l
          · by_cases u5 : (k + 2) ≤ (C.app l)
            · by_cases u6 : ((C.app l) + 1) ≤ (C.app (C.app l))
              · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                right
                apply signature52_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
              · have u6 : (C.app (C.app l)) ≤ (C.app l) := by omega
                by_cases u7 : ((C.app (C.app l)) + 1) ≤ (C.app l)
                · have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature52_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
                · have u7 : (C.app l) ≤ (C.app (C.app l)) := by omega
                  have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
                  right
                  apply signature52_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : (C.app l) ≤ (k + 1) := by omega
              have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
              right
              apply signature52_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : l ≤ 0 := by omega
            have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature52_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · by_cases u4 : l ≤ (k + 1)
          · have cf2_1 : C.app l = C.app (k + 1) := congrArg C.app (by omega)
            have cf4_3 : C.app (C.app l) = C.app (C.app (k + 1)) := congrArg C.app (by omega)
            left
            refine ⟨l,1,?_,by decide,by decide,by omega,by omega⟩
            unfold InSolutions
            omega
          · have u4 : (k + 2) ≤ l := by omega
            right
            apply signature52_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf3_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature52_12 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    right
    apply signature52_13 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature53_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) ≤ l) ↔ True) (e3 : (InColumns C (C.app (k + 1))) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : (InSolutions C (k + 1)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature53_6 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : (InColumns C (k + 1)) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  simp only [v53,v63,v54,v64,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover53 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+3) ∨ allowed (v53 C k l) (v63 C k l) (v54 C k l) (v64 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature53_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
        · by_cases u4 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
          · right
            apply signature53_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
            right
            apply signature53_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
          right
          apply signature53_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature53_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature53_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature53_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature53_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    right
    apply signature53_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature54_0 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) ≤ l) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ k) ↔ True) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_1 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : (InColumns C (C.app (k + 1))) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_2 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_3 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((l + 1) ≤ (2^C.n)) ↔ True) (e5 : (InColumns C (C.app (k + 1))) ↔ False) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_4 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : (InSolutions C (k + 1)) ↔ False) (e4 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_5 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) < (C.app (k + 1))) ↔ False) (e4 : (InColumns C (k + 1)) ↔ True) (e5 : (l ≤ k) ↔ True) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_6 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) < (C.app (k + 1))) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_7 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((k + 1) < (C.app (k + 1))) ↔ False) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_8 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ True) (e3 : ((k + 1) < (C.app (k + 1))) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ False) (e6 : (k ≤ (2^C.n)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,e7,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_9 (C : Circuit) (k l : ℕ) (e0 : (((2^C.n) + 1) ≤ l) ↔ False) (e1 : ((2^C.n) ≤ k) ↔ False) (e2 : ((2^C.n) ≤ l) ↔ False) (e3 : ((k + 1) < (C.app (k + 1))) ↔ False) (e4 : ((k + 1) ≤ l) ↔ True) (e5 : ((l + 1) ≤ (2^C.n)) ↔ True) (e6 : (InSolutions C (k + 1)) ↔ True) (e7 : (l ≤ (2^C.n)) ↔ True) (e8 : (l ≤ k) ↔ False) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,e7,e8,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_10 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : ((l + 1) ≤ (2^C.n)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature54_11 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((k + 1) ≤ 2^C.n) ↔ False) (e3 : ((l + 1) ≤ (2^C.n)) ↔ False) (e4 : (InColumns C (k + 1)) ↔ False) (e5 : (k ≤ (2^C.n)) ↔ True) (e6 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  simp only [v54,v64,v55,v65,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover54 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+4) ∨ allowed (v54 C k l) (v64 C k l) (v55 C k l) (v65 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature54_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature54_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature54_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature54_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature54_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature54_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature54_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : l ≤ k
      · by_cases u3 : (C.app (k + 1)) ≤ k
        · right
          apply signature54_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ (C.app (k + 1)) := by omega
          have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
          right
          apply signature54_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature54_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature54_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature54_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature54_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (l + 1) ≤ (2^C.n)
    · right
      apply signature54_10 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ l := by omega
      right
      apply signature54_11 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

private theorem signature55_0 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_1 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : (k ≤ (2^C.n)) ↔ True) (e3 : (l ≤ (2^C.n)) ↔ True) (e4 : (l ≤ k) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_2 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) ≤ l) ↔ True) (e3 : ((l + 1) ≤ (2^C.n)) ↔ True) (e4 : (InColumns C (C.app (k + 1))) ↔ False) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_3 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : (InSolutions C (k + 1)) ↔ False) (e3 : (l ≤ k) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_4 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ True) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (k ≤ (2^C.n)) ↔ True) (e4 : (l ≤ (2^C.n)) ↔ True) (e5 : (l ≤ k) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_5 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ True) (e4 : (l ≤ k) ↔ True) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_6 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (InSolutions C (k + 1)) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_7 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ False) (e1 : ((2^C.n) ≤ l) ↔ False) (e2 : ((k + 1) < (C.app (k + 1))) ↔ False) (e3 : ((k + 1) ≤ l) ↔ True) (e4 : ((l + 1) ≤ (2^C.n)) ↔ True) (e5 : (InSolutions C (k + 1)) ↔ True) (e6 : (l ≤ k) ↔ False) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,e5,e6,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_8 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ k) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : ((l + 1) ≤ (2^C.n)) ↔ True) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

private theorem signature55_9 (C : Circuit) (k l : ℕ) (e0 : ((2^C.n) ≤ l) ↔ True) (e1 : ((k + 1) ≤ 2^C.n) ↔ False) (e2 : ((l + 1) ≤ (2^C.n)) ↔ False) (e3 : (InColumns C (k + 1)) ↔ False) (e4 : (k ≤ (2^C.n)) ↔ True) (e5 : (l ≤ (2^C.n)) ↔ True) :
    allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  simp only [v55,v65,v56,v66,e0,e1,e2,e3,e4,e5,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,if_true,if_false]
  rfl

theorem cover55 (C : Circuit) (k l : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1) (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) : GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+5) ∨ allowed (v55 C k l) (v65 C k l) (v56 C k l) (v66 C k l) = true := by
  classical
  have ⟨lo0,hi0⟩ := rng 1
  have ⟨lo1,hi1⟩ := rng (k + 1)
  have ⟨lo2,hi2⟩ := rng (C.app (k + 1))
  by_cases u0 : (k + 1) ≤ (2^C.n)
  · by_cases u1 : (k + 2) ≤ (C.app (k + 1))
    · by_cases u2 : l ≤ k
      · right
        apply signature55_0 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (k + 1) ≤ l := by omega
        by_cases u3 : (2^C.n) ≤ l
        · right
          apply signature55_1 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (l + 1) ≤ (2^C.n) := by omega
          by_cases u4 : (C.app (k + 1)) ≤ (C.app (C.app (k + 1)))
          · by_cases u5 : (C.app (C.app (k + 1))) ≤ (C.app (k + 1))
            · right
              apply signature55_2 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
            · have u5 : ((C.app (k + 1)) + 1) ≤ (C.app (C.app (k + 1))) := by omega
              right
              apply signature55_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : ((C.app (C.app (k + 1))) + 1) ≤ (C.app (k + 1)) := by omega
            right
            apply signature55_3 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (C.app (k + 1)) ≤ (k + 1) := by omega
      by_cases u2 : (2^C.n) ≤ l
      · right
        apply signature55_4 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
      · have u2 : (l + 1) ≤ (2^C.n) := by omega
        by_cases u3 : l ≤ k
        · by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature55_5 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature55_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
        · have u3 : (k + 1) ≤ l := by omega
          by_cases u4 : (C.app (k + 1)) ≤ k
          · right
            apply signature55_7 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
          · have u4 : (k + 1) ≤ (C.app (k + 1)) := by omega
            have cf2_1 : C.app (C.app (k + 1)) = C.app (k + 1) := congrArg C.app (by omega)
            right
            apply signature55_6 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
  · have u0 : (2^C.n) ≤ k := by omega
    by_cases u1 : (l + 1) ≤ (2^C.n)
    · right
      apply signature55_8 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
    · have u1 : (2^C.n) ≤ l := by omega
      right
      apply signature55_9 C k l <;> simp only [iff_true,iff_false] <;> first | omega | (simp only [InColumns,InSolutions]; omega)
end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXPatterns
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem residue (C : Circuit) (k l r s : ℕ) (hk : k ≤ 2^C.n) (hl : l ≤ 2^C.n)
    (hr : r < 6) (hs : s < 6) (hN : 3 ≤ 2^C.n) (h1 : 1 < C.app 1)
    (rng : ∀ j, 1 ≤ C.app j ∧ C.app j ≤ 2^C.n) :
    GroupXOrbit.IndexedX C (6*(k:ℤ)+r) (6*(l:ℤ)+s) ∨
      Allowed C (6*(k:ℤ)+r) (6*(l:ℤ)+s) := by
  have cases6 (w : ℕ) (hw : w < 6) : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases cases6 r hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases6 s hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+1)) = true
    rw [vertex00 C k l,vertex10 C k l,vertex01 C k l,vertex11 C k l]
    exact cover00 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+2)) = true
    rw [vertex01 C k l,vertex11 C k l,vertex02 C k l,vertex12 C k l]
    exact cover01 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+3)) = true
    rw [vertex02 C k l,vertex12 C k l,vertex03 C k l,vertex13 C k l]
    exact cover02 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+4)) = true
    rw [vertex03 C k l,vertex13 C k l,vertex04 C k l,vertex14 C k l]
    exact cover03 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+5)) = true
    rw [vertex04 C k l,vertex14 C k l,vertex05 C k l,vertex15 C k l]
    exact cover04 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+0) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+0) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+0) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+6)) = true
    rw [vertex05 C k l,vertex15 C k l,vertex06 C k l,vertex16 C k l]
    exact cover05 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+1)) = true
    rw [vertex10 C k l,vertex20 C k l,vertex11 C k l,vertex21 C k l]
    exact cover10 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+2)) = true
    rw [vertex11 C k l,vertex21 C k l,vertex12 C k l,vertex22 C k l]
    exact cover11 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+3)) = true
    rw [vertex12 C k l,vertex22 C k l,vertex13 C k l,vertex23 C k l]
    exact cover12 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+4)) = true
    rw [vertex13 C k l,vertex23 C k l,vertex14 C k l,vertex24 C k l]
    exact cover13 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+5)) = true
    rw [vertex14 C k l,vertex24 C k l,vertex15 C k l,vertex25 C k l]
    exact cover14 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+1) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+1) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+1) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+6)) = true
    rw [vertex15 C k l,vertex25 C k l,vertex16 C k l,vertex26 C k l]
    exact cover15 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+1)) = true
    rw [vertex20 C k l,vertex30 C k l,vertex21 C k l,vertex31 C k l]
    exact cover20 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+2)) = true
    rw [vertex21 C k l,vertex31 C k l,vertex22 C k l,vertex32 C k l]
    exact cover21 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+3)) = true
    rw [vertex22 C k l,vertex32 C k l,vertex23 C k l,vertex33 C k l]
    exact cover22 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+4)) = true
    rw [vertex23 C k l,vertex33 C k l,vertex24 C k l,vertex34 C k l]
    exact cover23 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+5)) = true
    rw [vertex24 C k l,vertex34 C k l,vertex25 C k l,vertex35 C k l]
    exact cover24 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+2) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+2) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+2) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+6)) = true
    rw [vertex25 C k l,vertex35 C k l,vertex26 C k l,vertex36 C k l]
    exact cover25 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+1)) = true
    rw [vertex30 C k l,vertex40 C k l,vertex31 C k l,vertex41 C k l]
    exact cover30 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+2)) = true
    rw [vertex31 C k l,vertex41 C k l,vertex32 C k l,vertex42 C k l]
    exact cover31 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+3)) = true
    rw [vertex32 C k l,vertex42 C k l,vertex33 C k l,vertex43 C k l]
    exact cover32 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+4)) = true
    rw [vertex33 C k l,vertex43 C k l,vertex34 C k l,vertex44 C k l]
    exact cover33 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+5)) = true
    rw [vertex34 C k l,vertex44 C k l,vertex35 C k l,vertex45 C k l]
    exact cover34 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+3) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+3) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+3) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+6)) = true
    rw [vertex35 C k l,vertex45 C k l,vertex36 C k l,vertex46 C k l]
    exact cover35 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+1)) = true
    rw [vertex40 C k l,vertex50 C k l,vertex41 C k l,vertex51 C k l]
    exact cover40 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+2)) = true
    rw [vertex41 C k l,vertex51 C k l,vertex42 C k l,vertex52 C k l]
    exact cover41 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+3)) = true
    rw [vertex42 C k l,vertex52 C k l,vertex43 C k l,vertex53 C k l]
    exact cover42 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+4)) = true
    rw [vertex43 C k l,vertex53 C k l,vertex44 C k l,vertex54 C k l]
    exact cover43 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+5)) = true
    rw [vertex44 C k l,vertex54 C k l,vertex45 C k l,vertex55 C k l]
    exact cover44 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+4) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+4) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+4) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+6)) = true
    rw [vertex45 C k l,vertex55 C k l,vertex46 C k l,vertex56 C k l]
    exact cover45 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+0) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+0)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+1)) = true
    rw [vertex50 C k l,vertex60 C k l,vertex51 C k l,vertex61 C k l]
    exact cover50 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+1) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+1)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+2)) = true
    rw [vertex51 C k l,vertex61 C k l,vertex52 C k l,vertex62 C k l]
    exact cover51 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+2) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+2)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+3)) = true
    rw [vertex52 C k l,vertex62 C k l,vertex53 C k l,vertex63 C k l]
    exact cover52 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+3) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+3)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+4)) = true
    rw [vertex53 C k l,vertex63 C k l,vertex54 C k l,vertex64 C k l]
    exact cover53 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+4) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+4)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+5)) = true
    rw [vertex54 C k l,vertex64 C k l,vertex55 C k l,vertex65 C k l]
    exact cover54 C k l hk hl hN h1 rng
  · simp only [Allowed,add_assoc]
    change GroupXOrbit.IndexedX C (6*(k:ℤ)+5) (6*(l:ℤ)+5) ∨ allowed (point C (6*(k:ℤ)+5) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+5)) (point C (6*(k:ℤ)+5) (6*(l:ℤ)+6)) (point C (6*(k:ℤ)+6) (6*(l:ℤ)+6)) = true
    rw [vertex55 C k l,vertex65 C k l,vertex56 C k l,vertex66 C k l]
    exact cover55 C k l hk hl hN h1 rng

theorem coverage (C : Circuit) (hC : C.WF) (h1 : 1 < C.app 1)
    (hN : 10^40 ≤ gridN C.n) (a b : ℤ) (ha : 0 ≤ a ∧ a < gridN C.n)
    (hb : 0 ≤ b ∧ b < gridN C.n) :
    GroupXOrbit.IndexedX C a b ∨ Allowed C a b := by
  have hne : (3:ℕ) ≤ 2^C.n := by unfold gridN at hN; omega
  have hgrid : (gridN C.n:ℤ) = 6*((2^C.n:ℕ):ℤ)+6 := by simp [gridN]
  let k := (a/6).toNat
  let l := (b/6).toNat
  let r := (a%6).toNat
  let s := (b%6).toNat
  have hdecomp (x : ℤ) (hx : 0 ≤ x ∧ x < gridN C.n) :
      (x/6).toNat ≤ 2^C.n ∧ (x%6).toNat < 6 ∧ x = 6*((x/6).toNat : ℤ) + (x%6).toNat := by omega
  obtain ⟨hk,hr,ea⟩ := hdecomp a ha
  obtain ⟨hl,hs,eb⟩ := hdecomp b hb
  have T := residue C k l r s hk hl hr hs hne h1 (outputs C hC)
  change GroupXOrbit.IndexedX C (6*((a/6).toNat:ℤ)+(a%6).toNat) (6*((b/6).toNat:ℤ)+(b%6).toNat) ∨ _ at T
  simpa only [← ea,← eb,k,l,r,s] using T

end ConstrSOSP.GroupXPatterns

namespace ConstrSOSP.GroupXCert
open GroupXOrbit
noncomputable def shape (N x y : ℝ) (q0 q1 q2 q3 : Colour) (d0 d1 d2 d3 : Dir) : Cell :=
  ⟨colourPhi N q0 x y,colourPhi N q1 (x+1) y,colourPhi N q2 x (y+1),
   colourPhi N q3 (x+1) (y+1),d0,d1,d2,d3⟩


theorem certBRBRRRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .red .blue .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBRBRRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .red .red .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBRBUBRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .right .up .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBRBUBRBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .right .up .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBRBUBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .right .up .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.up,.up,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).2.2.2
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBUBUBRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .up .up .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBUBUBRBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .up .up .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBUBUBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .blue .blue .blue .up .up .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBUMUBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .black .blue .blue .up .up .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .black (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certBURRBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .red .blue .blue .up .right .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.right,.up,.up⟩
  have h : Excluded t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨0,(z1-z0),(-1),(-2),.up,.right,.up,.up⟩
    have eqt : t = rep.shift z0 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftExcl
    intro X Y hX hY
    apply (proposition_5_3_groups_A_E X Y hX hY).2.2.2.1 (z1-z0)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h

theorem certBURRBURR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .blue .red .blue .red .up .right .up .right) (-1/2) eps0 := by
  let z0 := colourPhi N .blue x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.right,.up,.right⟩
  have h : Excluded t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨0,((z3-z0)-1),(-1),(z3-z0),.up,.right,.up,.right⟩
    have eqt : t = rep.shift z0 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftExcl
    intro X Y hX hY
    apply (proposition_5_3_groups_A_E X Y hX hY).2.2.2.2 (z3-z0)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h

theorem certGLGLGLGL (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .green .green .left .left .left .left) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .green x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z1,z0,z3,z2,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z2 z1 z0 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGLGLODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .orange .orange .left .left .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z3,z2,z1,z0,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z0 z3 z2 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUBUMU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .blue .black .up .up .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .black (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUGLGL (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .green .green .up .up .left .left) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .green x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z1,z0,z3,z2,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z2 z1 z0 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUGUGU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .green .green .up .up .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .green x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUMLGL (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .black .green .up .up .left .left) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .black x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z1,z0,z3,z2,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z2 z1 z0 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUMLML (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .black .black .up .up .left .left) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .black x (y+1)
  let z3 := colourPhi N .black (x+1) (y+1)
  let t : Cell := ⟨z1,z0,z3,z2,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z2 z1 z0 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGUMLRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .black .red .up .up .left .right) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .black x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.up,.left,.right⟩
  have h : Excluded t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨((z3-z2)+(z1-z3)-1),((z3-z2)+(z1-z3)),0,(z3-z2),.up,.up,.left,.right⟩
    have eqt : t = rep.shift z2 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftExcl
    intro X Y hX hY
    apply (proposition_5_3_groups_A_E X Y hX hY).1 (z3-z2) (z1-z3)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h

theorem certGUGUMUML (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .black .black .up .up .up .left) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .black x (y+1)
  let z3 := colourPhi N .black (x+1) (y+1)
  let t : Cell := ⟨z1,z0,z3,z2,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z2 z1 z0 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGURRBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .red .blue .up .up .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certGUGURRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .green .green .red .red .up .up .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .green x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certMLGLRDGL (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .black .green .red .green .left .left .down .left) (-1/2) eps0 := by
  let z0 := colourPhi N .black x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z3,z1,z2,z0,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z0 z3 z1 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certMLMLRRRD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .black .black .red .red .left .left .right .down) (-1/2) eps0 := by
  let z0 := colourPhi N .black x y
  let z1 := colourPhi N .black (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.left,.left,.right,.down⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨0,1,((z3-z0)+1),(z3-z0),.left,.left,.right,.down⟩
    have eqt : t = rep.shift z0 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftGrad
    intro X Y hX hY
    apply (proposition_5_3_groups_F_G X Y hX hY).1 (z3-z0)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certMLMLRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .black .black .red .red .left .left .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .black x y
  let z1 := colourPhi N .black (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z1,z3,z0,z2,.up,.down,.up,.down⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨0,((z2-z1)-1),(-1),(z2-z1),.up,.down,.up,.down⟩
    have eqt : t = rep.shift z1 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftGrad
    intro X Y hX hY
    apply (proposition_5_3_groups_F_G X Y hX hY).2 (z2-z1)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certMLRRRDRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .black .red .red .red .left .right .down .right) (-1/2) eps0 := by
  let z0 := colourPhi N .black x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.left,.right,.down,.right⟩
  have h : Excluded t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨0,((z2-z0)-2),(z2-z0),((z2-z0)-1),.left,.right,.down,.right⟩
    have eqt : t = rep.shift z0 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftExcl
    intro X Y hX hY
    apply (proposition_5_3_groups_A_E X Y hX hY).2.2.1 (z2-z0)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h

theorem certMUMLBURR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .black .black .blue .red .up .left .up .right) (-1/2) eps0 := by
  let z0 := colourPhi N .black x y
  let z1 := colourPhi N .black (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.up,.left,.up,.right⟩
  have h : Excluded t (-1/2) (eps0:ℝ) := by
    let rep : Cell := ⟨((z1-z2)-1),(z1-z2),0,(z3-z2),.up,.left,.up,.right⟩
    have eqt : t = rep.shift z2 := by
      dsimp [t,rep,Cell.shift,z0,z1,z2,z3,colourPhi]; congr 1 <;> ring
    rw [eqt]; apply shiftExcl
    intro X Y hX hY
    apply (proposition_5_3_groups_A_E X Y hX hY).2.1 (9999*N) (z3-z2) (z1-z2)
    all_goals (try dsimp [z0,z1,z2,z3,colourPhi]); linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h

theorem certODODODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .orange .orange .orange .down .down .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .orange (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certORGUORGU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .green .orange .green .right .up .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certORGUORRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .green .orange .red .right .up .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certORODOROD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .orange .orange .orange .right .down .right .down) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .orange (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certOROROROR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .orange .orange .orange .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .orange (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certORRROROD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .red .orange .orange .right .right .right .down) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certORRRORRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .orange .red .orange .red .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .orange x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDGLODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .green .orange .orange .down .left .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z3,z2,z1,z0,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z0 z3 z2 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDGLRDGL (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .green .red .green .down .left .down .left) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .green (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .green (x+1) (y+1)
  let t : Cell := ⟨z3,z1,z2,z0,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z0 z3 z1 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDRDODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .orange .orange .down .down .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDRDRDRD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .down .down .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDRRODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .orange .orange .down .right .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨(-z1),(-z0),(-z3),(-z2),.right,.up,.up,.up⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z3) (-z2) (-z1) (-z0) X Y hX hY).2.2.2
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDRRRDRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .down .right .down .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨(-z1),(-z3),(-z0),(-z2),.up,.up,.right,.right⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z0) (-z2) (-z1) (-z3) X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRDRRRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .down .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨(-z1),(-z3),(-z0),(-z2),.up,.up,.right,.up⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z0) (-z2) (-z1) (-z3) X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRBRBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .blue .blue .blue .right .right .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨(-z3),(-z2),(-z1),(-z0),.up,.up,.right,.right⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z1) (-z0) (-z3) (-z2) X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRBRRRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .blue .red .blue .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRBRRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .blue .red .red .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRBUBRBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .blue .blue .blue .right .up .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRBURRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .blue .red .blue .right .up .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .blue (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z2,z1,z3,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z1 z3 z0 z2 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRDODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .orange .orange .right .down .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z3,z0,z1,.up,.up,.right,.up⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z0 z1 z2 z3 X Y hX hY).2.2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRDRRRD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .right .down .right .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z2,z0,z3,z1,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z3 z1 z2 z0 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRDRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .right .down .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨(-z1),(-z3),(-z0),(-z2),.right,.up,.up,.up⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z0) (-z2) (-z1) (-z3) X Y hX hY).2.2.2
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRRBUBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .blue .blue .right .right .up .up) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .blue x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨(-z3),(-z2),(-z1),(-z0),.up,.up,.right,.right⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z1) (-z0) (-z3) (-z2) X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRRODOD (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .orange .orange .right .right .down .down) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .orange x (y+1)
  let z3 := colourPhi N .orange (x+1) (y+1)
  let t : Cell := ⟨z2,z3,z0,z1,.up,.up,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z0 z1 z2 z3 X Y hX hY).2.1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := swapGrad h
  have h := flipGrad h
  have h := swapGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRRRRBR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .blue .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRRRRBU (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .blue .right .right .right .up) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .blue (x+1) (y+1)
  let t : Cell := ⟨(-z3),(-z1),(-z2),(-z0),.right,.up,.up,.up⟩
  have h : GradEverywhere t (1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (1/2) (by norm_num) (-z2) (-z0) (-z3) (-z1) X Y hX hY).2.2.2
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  have h := negGrad h
  have h := flipGrad h
  have h := swapGrad h
  have h := flipGrad h
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY

theorem certRRRRRRRR (N x y : ℝ) (hn : 10^40 ≤ N) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    Excluded (shape N x y .red .red .red .red .right .right .right .right) (-1/2) eps0 := by
  let z0 := colourPhi N .red x y
  let z1 := colourPhi N .red (x+1) y
  let z2 := colourPhi N .red x (y+1)
  let z3 := colourPhi N .red (x+1) (y+1)
  let t : Cell := ⟨z0,z1,z2,z3,.right,.right,.right,.right⟩
  have h : GradEverywhere t (-1/2) (eps0:ℝ) := by
    intro X Y hX hY
    apply (proposition_5_3_groups_1_4 (-1/2) (by norm_num) z2 z3 z0 z1 X Y hX hY).1
    all_goals dsimp [z0,z1,z2,z3,colourPhi]; linarith [hx.1,hx.2,hy.1,hy.2]
  intro X Y hX hY; apply Or.inl
  simpa [div_eq_mul_inv,shape,t,z0,z1,z2,z3,Cell.flip,Cell.swap,Cell.neg,Cell.reflectArrow,Cell.swapArrow,Cell.negArrow] using h X Y hX hY
end ConstrSOSP.GroupXCert

open ConstrSOSP
namespace ConstrSOSP.GroupXCert
open GroupXPatterns GroupXOrbit
private def unpack (k : ℕ) : Colour × Dir :=
  (match k/4 with | 0 => .blue | 1 => .black | 2 => .red | 3 => .green | _ => .orange,
   match k%4 with | 0 => .right | 1 => .up | 2 => .left | _ => .down)
private theorem tag_correct (c : Colour) (d : Dir) : unpack (tag c d) = (c,d) := by
  cases c <;> cases d <;> rfl

private theorem vertex (C : Circuit) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ gridN C.n)
    (hb : 0 ≤ b ∧ b ≤ gridN C.n) :
    (CookLocal.value C a b : ℝ) = colourPhi (gridN C.n:ℝ) (unpack (point C a b)).1 a b ∧
    CookLocal.direction C a b = (unpack (point C a b)).2 := by
  simp only [point,tag_correct]
  rw [CookLocal.value_cast]
  simp [cornerVal,CookLocal.direction,CookLocal.clamped,max_eq_right ha.1,max_eq_right hb.1,
    min_eq_right ha.2,min_eq_right hb.2,CookLocal.colour_eq]

private noncomputable def coded (N x y : ℝ) (a b c d : ℕ) :=
  shape N x y (unpack a).1 (unpack b).1 (unpack c).1 (unpack d).1
    (unpack a).2 (unpack b).2 (unpack c).2 (unpack d).2

private theorem grid_coded (C : Circuit) (a b : ℤ)
    (ha : 0 ≤ a ∧ a < gridN C.n) (hb : 0 ≤ b ∧ b < gridN C.n) :
    grid C a b = coded (gridN C.n) a b (point C a b) (point C (a+1) b)
      (point C a (b+1)) (point C (a+1) (b+1)) := by
  have p := vertex C a b (by omega) (by omega)
  have q := vertex C (a+1) b (by omega) (by omega)
  have r := vertex C a (b+1) (by omega) (by omega)
  have s := vertex C (a+1) (b+1) (by omega) (by omega)
  simp [grid,coded,shape,p.1,q.1,r.1,s.1,p.2,q.2,r.2,s.2]

theorem certified (C : Circuit) (hN : 10^40 ≤ gridN C.n) (a b : ℤ)
    (ha : 0 ≤ a ∧ a < gridN C.n) (hb : 0 ≤ b ∧ b < gridN C.n)
    (ok : Allowed C a b) : Excluded (grid C a b) (-1/2) eps0 := by
  rw [grid_coded C a b ha hb]
  have hn : (10:ℝ)^40 ≤ gridN C.n := by exact_mod_cast hN
  have hx : (0:ℝ) ≤ a ∧ (a:ℝ) ≤ gridN C.n := ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2.le⟩
  have hy : (0:ℝ) ≤ b ∧ (b:ℝ) ≤ gridN C.n := ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2.le⟩
  generalize ee : point C a b = v at *
  generalize ef : point C (a+1) b = w at *
  generalize eg : point C a (b+1) = x at *
  generalize eh : point C (a+1) (b+1) = y at *
  have inds : allowed v w x y = true := by simpa only [Allowed,ee,ef,eg,eh] using ok
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at inds
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRRRRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRRRRBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRRRRBR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRRODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRRBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRDRRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRDRRRD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRRDODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRBURRBR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRBUBRBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRBRRRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRBRRRBR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRRBRBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDRRRRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDRRRDRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDRRODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDRDRDRD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDRDODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDGLRDGL _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certRDGLODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certORRRORRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certORRROROD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certOROROROR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certORODOROD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certORGUORRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certORGUORGU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certODODODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certMUMLBURR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certMLRRRDRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certMLMLRRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certMLMLRRRD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certMLGLRDGL _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGURRRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGURRBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUMUML _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUMLRR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUMLML _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUMLGL _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUGUGU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUGLGL _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGUGUBUMU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGLGLODOD _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certGLGLGLGL _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBURRBURR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBURRBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBUMUBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBUBUBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBUBUBRBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBUBUBRBR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBRBUBUBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBRBUBRBU _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBRBUBRBR _ _ _ hn hx hy
  rcases inds with inds | ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩
  rotate_left
  · rw [e0,e1,e2,e3]; exact certBRBRRRRR _ _ _ hn hx hy
  obtain ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩ := inds
  rw [e0,e1,e2,e3]; exact certBRBRRRBR _ _ _ hn hx hy
end ConstrSOSP.GroupXCert

open ConstrSOSP

theorem solution (C : Circuit) (hC : C.WF) (h1 : 1 < C.app 1)
    (hN : 10 ^ 40 ≤ gridN C.n) :
    (∀ z : Fin 2 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ (gridN C.n : ℝ)) →
      (∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (gridN C.n : ℝ)) → fGrid C z ≤ fGrid C w) →
      ∀ i, 0 < z i ∧ z i < (gridN C.n : ℝ)) ∧
    ∀ z : Fin 2 → ℝ, (∀ i, 0 < z i ∧ z i < (gridN C.n : ℝ)) →
      ApproxVI.euclNorm (gradVec (fGrid C) z) ≤ (eps0 : ℝ) →
      (∀ y : Fin 2 → ℝ, ApproxVI.euclNorm y = 1 → -(eps0 : ℝ) ≤ y ⬝ᵥ Matrix.mulVec (hessMat (fGrid C) z) y) →
      InGroupXCell C z := by
  constructor
  · exact GroupXInterior.minimizer C h1 (by omega)
  · intro z hz hg hH
    refine GroupXOrbit.localisation_from_cover C (eps0:ℝ) (smooth_cell_interp _ _ _ _) ?_ z hz hg hH
    intro a b ha hb
    rcases GroupXPatterns.coverage C hC h1 hN a b ha hb with hx | ok
    · exact Or.inl hx
    · exact Or.inr (GroupXCert.certified C hN a b ha hb ok)

#print axioms solution
