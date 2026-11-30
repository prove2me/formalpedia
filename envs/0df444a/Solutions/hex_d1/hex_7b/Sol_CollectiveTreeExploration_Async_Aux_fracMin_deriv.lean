-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Aux.fracMin_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:09:48.855562+00:00
-- url     : https://prove2.me/submissions/726c9ad9-7b83-4431-bbb5-98c7985d0560

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static

namespace CollectiveTreeExploration.Async.DV
open CollectiveTreeExploration.Async
open scoped BigOperators
open Classical
structure DepthData (T : WTree) where
  dep : ℕ → ℕ
  root_mem : T.root ∈ T.V
  par_mem : ∀ x ∈ T.V, T.par x ∈ T.V
  par_root : T.par T.root = T.root
  dep_root : dep T.root = 0
  dep_par : ∀ x ∈ T.V, x ≠ T.root → dep (T.par x) + 1 = dep x
  len_pos : ∀ x ∈ T.V, x ≠ T.root → 0 < T.len x
theorem depthData {T : WTree} (hT : T.IsGameTree) : Nonempty (DepthData T) := by
  obtain ⟨B, hBr, hBp, hBW⟩ := hT.positiveTree
  have hroot : T.root ∈ T.V := hBr ▸ B.root.property
  have hpm : ∀ x ∈ T.V, T.par x ∈ T.V := fun x hx => (hBp ⟨x, hx⟩) ▸ (B.parent ⟨x, hx⟩).property
  have hBroot : B.root = ⟨T.root, hroot⟩ := Subtype.ext hBr
  refine ⟨⟨fun x => if h : x ∈ T.V then B.depth ⟨x, h⟩ else 0, hroot, hpm, ?_, ?_, ?_, ?_⟩⟩
  · have := hBp B.root
    rw [B.parent_root, hBr] at this
    exact this.symm
  · simp only [dif_pos hroot]
    rw [← hBroot]; exact B.depth_root
  · intro x hx hne
    simp only [dif_pos hx, dif_pos (hpm x hx)]
    have hne' : (⟨x, hx⟩ : {v // v ∈ T.V}) ≠ B.root := by
      intro h; apply hne; rw [← hBr, ← h]
    have h1 := B.depth_parent ⟨x, hx⟩ hne'
    have h2 : B.parent ⟨x, hx⟩ = ⟨T.par x, hpm x hx⟩ := Subtype.ext (hBp ⟨x, hx⟩)
    rw [h2] at h1; exact h1
  · intro x hx hne
    have hne' : (⟨x, hx⟩ : {v // v ∈ T.V}) ≠ B.root := by
      intro h; apply hne; rw [← hBr, ← h]
    have := B.W_pos ⟨x, hx⟩ hne'
    rwa [hBW ⟨x, hx⟩ hne] at this
theorem desc_refl {T : WTree} (x : ℕ) : T.Desc x x := ⟨0, rfl⟩
theorem desc_trans {T : WTree} {x y z : ℕ} (h1 : T.Desc x y) (h2 : T.Desc y z) : T.Desc x z := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact ⟨b + a, by rw [Function.iterate_add_apply]⟩
theorem desc_par {T : WTree} (x : ℕ) : T.Desc x (T.par x) := ⟨1, rfl⟩
theorem leaves_sub {T : WTree} {x : ℕ} (hx : x ∈ T.leaves) : x ∈ T.V := (Finset.mem_filter.mp hx).1
namespace DepthData
variable {T : WTree} (D : DepthData T)
include D
theorem par_ne {x : ℕ} (hx : x ∈ T.V) (hr : x ≠ T.root) : T.par x ≠ x := by
  intro h; have := D.dep_par x hx hr; rw [h] at this; omega
theorem dep_eq_zero {x : ℕ} (hx : x ∈ T.V) (h0 : D.dep x = 0) : x = T.root := by
  by_contra hr; have := D.dep_par x hx hr; omega
theorem iter_mem {x : ℕ} (hx : x ∈ T.V) (n : ℕ) : T.par^[n] x ∈ T.V := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact D.par_mem _ ih
theorem iter_root (n : ℕ) : T.par^[n] T.root = T.root :=
  Function.iterate_fixed D.par_root n
theorem dep_iter {x : ℕ} (hx : x ∈ T.V) (n : ℕ) (hn : n ≤ D.dep x) :
    D.dep (T.par^[n] x) + n = D.dep x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hm := D.iter_mem hx n
    have hr : T.par^[n] x ≠ T.root := by
      intro h; rw [h, D.dep_root] at ih; omega
    have := D.dep_par _ hm hr
    omega
theorem iter_dep {x : ℕ} (hx : x ∈ T.V) : T.par^[D.dep x] x = T.root := by
  apply D.dep_eq_zero (D.iter_mem hx _)
  have := D.dep_iter hx (D.dep x) le_rfl; omega
theorem iter_ge {x : ℕ} (hx : x ∈ T.V) (n : ℕ) (hn : D.dep x ≤ n) : T.par^[n] x = T.root := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, D.iter_dep hx, D.iter_root]
theorem desc_root {x : ℕ} (hx : x ∈ T.V) : T.Desc x T.root := ⟨_, D.iter_dep hx⟩
theorem desc_mem {x y : ℕ} (hx : x ∈ T.V) (h : T.Desc x y) : y ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact D.iter_mem hx n
theorem desc_dep {x y : ℕ} (hx : x ∈ T.V) (h : T.Desc x y) : D.dep y ≤ D.dep x := by
  obtain ⟨n, rfl⟩ := h
  by_cases hn : n ≤ D.dep x
  · have := D.dep_iter hx n hn; omega
  · rw [D.iter_ge hx n (by omega), D.dep_root]; omega
theorem desc_antisymm {x y : ℕ} (hx : x ∈ T.V) (h1 : T.Desc x y) (h2 : T.Desc y x) : x = y := by
  have hy := D.desc_mem hx h1
  have e1 := D.desc_dep hx h1; have e2 := D.desc_dep hy h2
  obtain ⟨n, hn⟩ := h1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simpa using hn
  by_cases hle : n ≤ D.dep x
  · have := D.dep_iter hx n hle; rw [hn] at this; omega
  · have hyr := D.iter_ge hx n (by omega); rw [hn] at hyr
    subst hyr
    exact D.dep_eq_zero hx (by rw [D.dep_root] at e2; omega)
theorem desc_total {x a b : ℕ} (ha : T.Desc x a) (hb : T.Desc x b) : T.Desc a b ∨ T.Desc b a := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  rcases le_total i j with h | h
  · left; refine ⟨j - i, ?_⟩; rw [← Function.iterate_add_apply]; congr 1; omega
  · right; refine ⟨i - j, ?_⟩; rw [← Function.iterate_add_apply]; congr 1; omega
theorem leaf_desc {l x : ℕ} (hl : l ∈ T.leaves) (hx : x ∈ T.V) (h : T.Desc x l) : x = l := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hpx := D.par_mem x hx
    have := ih hpx hn
    by_cases hxl : x = l
    · exact hxl
    · exfalso
      have hc : x ∈ T.children l := by
        simp only [WTree.children, Finset.mem_filter]; exact ⟨hx, hxl, this⟩
      simp only [WTree.leaves, Finset.mem_filter] at hl
      rw [hl.2] at hc; simp at hc
theorem mass_leaf {l : ℕ} (hl : l ∈ T.leaves) (y : ℕ → ℝ) : T.mass y l = y l := by
  have hlV : l ∈ T.V := (Finset.mem_filter.mp hl).1
  unfold WTree.mass
  have : T.V.filter (fun v => T.Desc v l) = {l} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hd⟩; exact D.leaf_desc hl hv hd
    · rintro rfl; exact ⟨hlV, desc_refl _⟩
  rw [this, Finset.sum_singleton]
theorem mass_root (y : ℕ → ℝ) (hy : ∀ v, v ∉ T.leaves → y v = 0) :
    T.mass y T.root = ∑ ℓ ∈ T.leaves, y ℓ := by
  unfold WTree.mass
  have : T.V.filter (fun v => T.Desc v T.root) = T.V := by
    ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, D.desc_root h⟩⟩
  rw [this]
  symm
  apply Finset.sum_subset (fun x hx => leaves_sub hx)
  intro x _ hx; exact hy x hx
theorem pathVerts_split {a b c : ℕ} (ha : a ∈ T.V) (hab : T.Desc a b) (hbc : T.Desc b c) :
    T.pathVerts a c = T.pathVerts a b ∪ T.pathVerts b c ∧
      Disjoint (T.pathVerts a b) (T.pathVerts b c) := by
  have hb := D.desc_mem ha hab
  constructor
  · ext x; simp only [WTree.pathVerts, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hax, hxc, hxne⟩
      rcases D.desc_total hax hab with h | h
      · by_cases hxb : x = b
        · subst hxb; right; exact ⟨hx, desc_refl _, hxc, hxne⟩
        · left; exact ⟨hx, hax, h, hxb⟩
      · right; exact ⟨hx, h, hxc, hxne⟩
    · rintro (⟨hx, hax, hxb, hne⟩ | ⟨hx, hbx, hxc, hne⟩)
      · refine ⟨hx, hax, desc_trans hxb hbc, ?_⟩
        rintro rfl
        exact hne (D.desc_antisymm hx hxb hbc)
      · exact ⟨hx, desc_trans hab hbx, hxc, hne⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [WTree.pathVerts, Finset.mem_filter] at h1 h2
    exact h1.2.2.2 (D.desc_antisymm h1.1 h1.2.2.1 h2.2.1)
end DepthData
end CollectiveTreeExploration.Async.DV


namespace CollectiveTreeExploration.Async.DV.Alg
open scoped BigOperators
noncomputable section
variable (ε : ℝ) (O Ap dd : ℕ → ℝ) (m : ℕ) (k : ℝ)
def bb (t : ℕ) : ℝ := O t * Ap t ^ (-1 / ε)
def dl (L : ℝ) : ℕ → ℝ
  | 0 => L
  | t + 1 => dd (t + 1)
def R (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => ((dl dd L t + R L t) ^ (-1 / ε) + bb ε O Ap t) ^ (-ε)
def aa (L : ℝ) (t : ℕ) : ℝ := dl dd L t + R ε O Ap dd L t
def SS (L : ℝ) (t : ℕ) : ℝ := aa ε O Ap dd L t ^ (-1 / ε) + bb ε O Ap t
def ss (L : ℝ) (t : ℕ) : ℝ := aa ε O Ap dd L t ^ (-1 / ε) / SS ε O Ap dd L t
def MM (L : ℝ) (t : ℕ) : ℝ := k * ∏ i ∈ Finset.Ico t m, ss ε O Ap dd L i
def lam (L : ℝ) (t : ℕ) : ℝ := MM ε O Ap dd m k L (t + 1) * Ap t ^ (-1 / ε) / SS ε O Ap dd L t
def GG (L : ℝ) (t : ℕ) : ℝ := R ε O Ap dd L t * MM ε O Ap dd m k L t ^ ε
variable {ε O Ap dd m k}
variable (hε : 0 < ε) (hO : ∀ t, 0 ≤ O t) (hAp : ∀ t, 0 ≤ Ap t) (hdd : ∀ t, 0 < dd t) (hk : 0 < k)
include hε hO hAp hdd
theorem bb_nonneg (t : ℕ) : 0 ≤ bb ε O Ap t :=
  mul_nonneg (hO t) (Real.rpow_nonneg (hAp t) _)
theorem aa_pos {L : ℝ} (hL : 0 < L) (t : ℕ) : 0 < aa ε O Ap dd L t := by
  induction t with
  | zero => simp [aa, dl, R, hL]
  | succ t ih =>
    show 0 < dd (t+1) + ((dl dd L t + R ε O Ap dd L t) ^ (-1 / ε) + bb ε O Ap t) ^ (-ε)
    have h1 : 0 < (dl dd L t + R ε O Ap dd L t) ^ (-1 / ε) := Real.rpow_pos_of_pos ih _
    have h2 := bb_nonneg hε hO hAp hdd t
    have := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg h1 h2) (-ε)
    linarith [hdd (t + 1)]
theorem SS_pos {L : ℝ} (hL : 0 < L) (t : ℕ) : 0 < SS ε O Ap dd L t :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (aa_pos hε hO hAp hdd hL t) _)
    (bb_nonneg hε hO hAp hdd t)
theorem ss_pos {L : ℝ} (hL : 0 < L) (t : ℕ) : 0 < ss ε O Ap dd L t :=
  div_pos (Real.rpow_pos_of_pos (aa_pos hε hO hAp hdd hL t) _) (SS_pos hε hO hAp hdd hL t)
include hk in
theorem MM_pos {L : ℝ} (hL : 0 < L) (t : ℕ) : 0 < MM ε O Ap dd m k L t :=
  mul_pos hk (Finset.prod_pos fun i _ => ss_pos hε hO hAp hdd hL i)
omit hε hO hAp hdd in
theorem MM_m (L : ℝ) : MM ε O Ap dd m k L m = k := by simp [MM]
omit hε hO hAp hdd in
theorem MM_succ (L : ℝ) {t : ℕ} (ht : t < m) :
    MM ε O Ap dd m k L t = MM ε O Ap dd m k L (t + 1) * ss ε O Ap dd L t := by
  simp only [MM]; rw [Finset.prod_eq_prod_Ico_succ_bot ht]; ring
omit hε hO hAp hdd in
theorem R_succ_eq {L : ℝ} (t : ℕ) :
    R ε O Ap dd L (t + 1) = SS ε O Ap dd L t ^ (-ε) := rfl
theorem ss_rpow {L : ℝ} (hL : 0 < L) (t : ℕ) :
    ss ε O Ap dd L t ^ ε = (aa ε O Ap dd L t)⁻¹ / SS ε O Ap dd L t ^ ε := by
  have ha := aa_pos hε hO hAp hdd hL t
  have hS := SS_pos hε hO hAp hdd hL t
  unfold ss
  rw [Real.div_rpow (Real.rpow_nonneg ha.le _) hS.le, ← Real.rpow_mul ha.le]
  congr 1
  have : -1 / ε * ε = -1 := by field_simp
  rw [this, Real.rpow_neg_one]
include hk in
theorem GG_succ {L : ℝ} (hL : 0 < L) {t : ℕ} (ht : t < m) :
    dl dd L t * MM ε O Ap dd m k L t ^ ε + GG ε O Ap dd m k L t = GG ε O Ap dd m k L (t + 1) := by
  have ha := aa_pos hε hO hAp hdd hL t
  have hS := SS_pos hε hO hAp hdd hL t
  have hM := MM_pos (m := m) hε hO hAp hdd hk hL (t + 1)
  have hs := ss_pos hε hO hAp hdd hL t
  unfold GG
  rw [R_succ_eq, MM_succ L ht, Real.mul_rpow hM.le hs.le, ss_rpow hε hO hAp hdd hL t,
    Real.rpow_neg hS.le]
  have hae : dl dd L t + R ε O Ap dd L t = aa ε O Ap dd L t := rfl
  have hSe : 0 < SS ε O Ap dd L t ^ ε := Real.rpow_pos_of_pos hS _
  field_simp
  exact hae
include hk in
theorem lam_A {L : ℝ} (hL : 0 < L) (t : ℕ) (hA : 0 < Ap t) :
    lam ε O Ap dd m k L t ^ ε * Ap t = GG ε O Ap dd m k L (t + 1) := by
  have hS := SS_pos hε hO hAp hdd hL t
  have hM := MM_pos (m := m) hε hO hAp hdd hk hL (t + 1)
  unfold lam GG
  rw [R_succ_eq, Real.div_rpow (mul_nonneg hM.le (Real.rpow_nonneg hA.le _)) hS.le,
    Real.mul_rpow hM.le (Real.rpow_nonneg hA.le _), ← Real.rpow_mul hA.le, Real.rpow_neg hS.le]
  have : -1 / ε * ε = -1 := by field_simp
  rw [this, Real.rpow_neg_one]
  have hSe : 0 < SS ε O Ap dd L t ^ ε := Real.rpow_pos_of_pos hS _
  field_simp
include hk in
theorem lam_O {L : ℝ} (hL : 0 < L) {t : ℕ} (ht : t < m) :
    MM ε O Ap dd m k L (t + 1) = MM ε O Ap dd m k L t + lam ε O Ap dd m k L t * O t := by
  have hS := SS_pos hε hO hAp hdd hL t
  rw [MM_succ L ht]
  unfold lam ss
  have hSe : SS ε O Ap dd L t = aa ε O Ap dd L t ^ (-1 / ε) + bb ε O Ap t := rfl
  unfold bb at hSe
  field_simp
  rw [hSe]; ring
include hk in
theorem lam_nonneg {L : ℝ} (hL : 0 < L) (t : ℕ) : 0 ≤ lam ε O Ap dd m k L t :=
  div_nonneg (mul_nonneg (MM_pos (m := m) hε hO hAp hdd hk hL _).le (Real.rpow_nonneg (hAp t) _))
    (SS_pos hε hO hAp hdd hL t).le
include hk in
theorem lam_pos {L : ℝ} (hL : 0 < L) (t : ℕ) (hA : 0 < Ap t) : 0 < lam ε O Ap dd m k L t :=
  div_pos (mul_pos (MM_pos (m := m) hε hO hAp hdd hk hL _) (Real.rpow_pos_of_pos hA _))
    (SS_pos hε hO hAp hdd hL t)
theorem diff_R {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) : DifferentiableAt ℝ (fun L => R ε O Ap dd L t) L₀ := by
  induction t with
  | zero => exact differentiableAt_const (0:ℝ)
  | succ t ih =>
    have hdl : DifferentiableAt ℝ (fun L => dl dd L t) L₀ := by
      cases t with
      | zero => simp only [dl]; exact differentiableAt_id
      | succ t => simp only [dl]; exact differentiableAt_const _
    have ha := aa_pos hε hO hAp hdd hL t
    have hS := SS_pos hε hO hAp hdd hL t
    show DifferentiableAt ℝ (fun L => ((dl dd L t + R ε O Ap dd L t) ^ (-1 / ε) + bb ε O Ap t) ^ (-ε)) L₀
    exact (((hdl.add ih).rpow_const (Or.inl ha.ne')).add_const _).rpow_const (Or.inl hS.ne')
theorem diff_aa {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) : DifferentiableAt ℝ (fun L => aa ε O Ap dd L t) L₀ := by
  have hdl : DifferentiableAt ℝ (fun L => dl dd L t) L₀ := by
    cases t with
    | zero => simp only [dl]; exact differentiableAt_id
    | succ t => simp only [dl]; exact differentiableAt_const _
  exact hdl.add (diff_R hε hO hAp hdd hL t)
theorem diff_SS {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) : DifferentiableAt ℝ (fun L => SS ε O Ap dd L t) L₀ :=
  ((diff_aa hε hO hAp hdd hL t).rpow_const (Or.inl (aa_pos hε hO hAp hdd hL t).ne')).add_const _
theorem diff_ss {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) : DifferentiableAt ℝ (fun L => ss ε O Ap dd L t) L₀ :=
  ((diff_aa hε hO hAp hdd hL t).rpow_const (Or.inl (aa_pos hε hO hAp hdd hL t).ne')).div
    (diff_SS hε hO hAp hdd hL t) (SS_pos hε hO hAp hdd hL t).ne'
theorem diff_MM {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) :
    DifferentiableAt ℝ (fun L => MM ε O Ap dd m k L t) L₀ := by
  unfold MM
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.fun_finsetProd (fun i _ => diff_ss hε hO hAp hdd hL i)
theorem diff_lam {L₀ : ℝ} (hL : 0 < L₀) (t : ℕ) :
    DifferentiableAt ℝ (fun L => lam ε O Ap dd m k L t) L₀ :=
  ((diff_MM hε hO hAp hdd hL (t + 1)).mul_const _).div (diff_SS hε hO hAp hdd hL t)
    (SS_pos hε hO hAp hdd hL t).ne'
omit hε hO hAp hdd in
theorem GG_zero (L : ℝ) : GG ε O Ap dd m k L 0 = 0 := by simp [GG, R]
include hk in
theorem GG_tele {L : ℝ} (hL : 0 < L) (d : ℕ) : ∀ a, a + d = m →
    GG ε O Ap dd m k L a + ∑ i ∈ Finset.Ico a m, dl dd L i * MM ε O Ap dd m k L i ^ ε =
      GG ε O Ap dd m k L m := by
  induction d with
  | zero => intro a ha; simp at ha; subst ha; simp
  | succ d ih =>
    intro a ha
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < m)]
    have h1 := GG_succ hε hO hAp hdd hk hL (show a < m by omega)
    have h2 := ih (a + 1) (by omega)
    linarith
end
end CollectiveTreeExploration.Async.DV.Alg


namespace CollectiveTreeExploration.Async.DV
open CollectiveTreeExploration.Async
open scoped BigOperators
open Classical
noncomputable section
def pth (T : WTree) (l : ℕ) (i : ℕ) : ℕ := T.par^[i] l
def lev (T : WTree) (l : ℕ) (v : ℕ) : ℕ :=
  if h : ∃ i, T.Desc v (pth T l i) then Nat.find h else 0
namespace DepthData
variable {T : WTree} (D : DepthData T) {l : ℕ} (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
include D hl
theorem l_mem : l ∈ T.V := leaves_sub hl
theorem pth_mem (i : ℕ) : pth T l i ∈ T.V := D.iter_mem (leaves_sub hl) i
omit D hl in
theorem pth_zero : pth T l 0 = l := rfl
omit D hl in
theorem pth_succ (i : ℕ) : pth T l (i + 1) = T.par (pth T l i) := by
  simp only [pth]; rw [Function.iterate_succ_apply']
theorem pth_dep : pth T l (D.dep l) = T.root := D.iter_dep (leaves_sub hl)
theorem pth_ge (i : ℕ) (hi : D.dep l ≤ i) : pth T l i = T.root := D.iter_ge (leaves_sub hl) i hi
theorem dep_pth (i : ℕ) (hi : i ≤ D.dep l) : D.dep (pth T l i) + i = D.dep l :=
  D.dep_iter (leaves_sub hl) i hi
theorem pth_ne_root (i : ℕ) (hi : i < D.dep l) : pth T l i ≠ T.root := by
  intro h; have := D.dep_pth hl i hi.le; rw [h, D.dep_root] at this; omega
omit D hl in
theorem desc_pth_le {i j : ℕ} (h : i ≤ j) : T.Desc (pth T l i) (pth T l j) := by
  refine ⟨j - i, ?_⟩; simp only [pth]; rw [← Function.iterate_add_apply]; congr 1; omega
theorem pth_inj {i j : ℕ} (hi : i ≤ D.dep l) (hj : j ≤ D.dep l) (h : pth T l i = pth T l j) : i = j := by
  have h1 := D.dep_pth hl i hi; have h2 := D.dep_pth hl j hj; rw [h] at h1; omega
theorem desc_pth_iff {i j : ℕ} (hi : i ≤ D.dep l) (hj : j ≤ D.dep l) :
    T.Desc (pth T l i) (pth T l j) ↔ i ≤ j := by
  constructor
  · intro h; by_contra hc
    have h2 : T.Desc (pth T l j) (pth T l i) := desc_pth_le (by omega)
    have := D.pth_inj hl hi hj (D.desc_antisymm (D.pth_mem hl i) h h2); omega
  · exact desc_pth_le
theorem lev_exists {v : ℕ} (hv : v ∈ T.V) : ∃ i, T.Desc v (pth T l i) :=
  ⟨D.dep l, by rw [D.pth_dep hl]; exact D.desc_root hv⟩
theorem lev_spec {v : ℕ} (hv : v ∈ T.V) : T.Desc v (pth T l (lev T l v)) := by
  unfold lev; rw [dif_pos (D.lev_exists hl hv)]; exact Nat.find_spec (D.lev_exists hl hv)
omit D hl in
theorem lev_min {v j : ℕ} (h : T.Desc v (pth T l j)) : lev T l v ≤ j := by
  unfold lev; rw [dif_pos ⟨j, h⟩]; exact Nat.find_min' _ h
theorem lev_le_iff {v : ℕ} (hv : v ∈ T.V) (j : ℕ) : lev T l v ≤ j ↔ T.Desc v (pth T l j) :=
  ⟨fun h => desc_trans (D.lev_spec hl hv) (desc_pth_le h), lev_min⟩
theorem lev_le_dep {v : ℕ} (hv : v ∈ T.V) : lev T l v ≤ D.dep l :=
  lev_min (by rw [D.pth_dep hl]; exact D.desc_root hv)
theorem lev_eq_zero_iff {v : ℕ} (hv : v ∈ T.V) : lev T l v = 0 ↔ v = l := by
  constructor
  · intro h; have := D.lev_spec hl hv; rw [h, pth_zero] at this
    exact D.leaf_desc hl hv this
  · rintro rfl; exact Nat.le_zero.mp (lev_min (desc_refl _))
theorem lev_pth {i : ℕ} (hi : i ≤ D.dep l) : lev T l (pth T l i) = i := by
  have hv := D.pth_mem hl i
  apply le_antisymm (lev_min (desc_refl _))
  have h1 := D.lev_spec hl hv
  have h2 := D.lev_le_dep hl hv
  exact (D.desc_pth_iff hl hi h2).mp h1
theorem offpath_lev {x v j : ℕ} (hx : x ∈ T.V) (hxl : lev T l x = j + 1)
    (hxne : x ≠ pth T l (j + 1)) (hv : v ∈ T.V) (hvx : T.Desc v x) : lev T l v = j + 1 := by
  have hxj : T.Desc x (pth T l (j + 1)) := (D.lev_le_iff hl hx _).mp hxl.le
  have h1 : lev T l v ≤ j + 1 := (D.lev_le_iff hl hv _).mpr (desc_trans hvx hxj)
  by_contra hne
  have h2 : T.Desc v (pth T l j) := (D.lev_le_iff hl hv _).mp (by omega)
  rcases D.desc_total hvx h2 with h | h
  · have := (D.lev_le_iff hl hx j).mpr h; omega
  · obtain ⟨t, ht⟩ := h
    have hx' : x = pth T l (t + j) := by rw [← ht]; simp only [pth]; rw [Function.iterate_add_apply]
    have hjm : j + 1 ≤ D.dep l := hxl ▸ D.lev_le_dep hl hx
    by_cases htm : t + j ≤ D.dep l
    · rw [hx', D.lev_pth hl htm] at hxl
      apply hxne; rw [hx']; congr 1 <;> omega
    · rw [hx', D.pth_ge hl _ (by omega)] at hxl
      rw [← D.pth_dep hl, D.lev_pth hl le_rfl] at hxl
      apply hxne; rw [hx', D.pth_ge hl _ (by omega), ← D.pth_dep hl]; congr 1 <;> omega
theorem pathVerts_pth (i : ℕ) (hi : i ≤ D.dep l) :
    T.pathVerts (pth T l i) T.root = (Finset.Ico i (D.dep l)).image (pth T l) := by
  ext x
  simp only [WTree.pathVerts, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hx, ⟨n, hn⟩, _, hxr⟩
    have hx' : x = pth T l (n + i) := by rw [← hn]; simp only [pth]; rw [Function.iterate_add_apply]
    refine ⟨n + i, ⟨by omega, ?_⟩, hx'.symm⟩
    by_contra hc; exact hxr (by rw [hx']; exact D.pth_ge hl _ (by omega))
  · rintro ⟨t, ⟨hit, htm⟩, rfl⟩
    exact ⟨D.pth_mem hl t, desc_pth_le hit, D.desc_root (D.pth_mem hl t), D.pth_ne_root hl t htm⟩
end DepthData
end
end CollectiveTreeExploration.Async.DV


namespace CollectiveTreeExploration.Async.DV
open CollectiveTreeExploration.Async
open scoped BigOperators
open Classical
noncomputable section
theorem eps_pos (k : ℕ) (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  apply div_pos (Real.log_pos (by norm_num))
  apply Real.log_pos
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith
theorem setLen_self (T : WTree) (l : ℕ) : T.setLen l (T.len l) = T := by
  cases T; simp [WTree.setLen]
theorem sl_leaves (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).leaves = T.leaves := rfl
theorem sl_mass (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).mass = T.mass := rfl
theorem sl_pathVerts (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).pathVerts = T.pathVerts := rfl
theorem sl_root (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).root = T.root := rfl
theorem sl_V (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).V = T.V := rfl
theorem sl_len (T : WTree) (l : ℕ) (L : ℝ) (u : ℕ) :
    (T.setLen l L).len u = if u = l then L else T.len u := by
  simp [WTree.setLen, Function.update_apply]
theorem setLen_game {T : WTree} (hT : T.IsGameTree) (l : ℕ) {L : ℝ} (hL : 0 < L) :
    (T.setLen l L).IsGameTree := by
  obtain ⟨B, hB1, hB2, hB3⟩ := hT.positiveTree
  let B' : PolylogKServer.HST.WTree {v // v ∈ T.V} :=
    { B with W := fun v => if v.val = l then L else B.W v,
             W_pos := fun v hv => by
               split_ifs with h
               · exact hL
               · exact B.W_pos v hv }
  have hW : ∀ v : {v // v ∈ T.V}, v.val ≠ T.root → B'.W v = (T.setLen l L).len v.val := by
    intro v hv
    show (if v.val = l then L else B.W v) = _
    rw [sl_len]; split_ifs with h
    · rfl
    · exact hB3 v hv
  exact ⟨⟨B', hB1, hB2, hW⟩, hT.branching⟩
def m0 (k : ℕ) (T : WTree) (l : ℕ) (i : ℕ) : ℝ := T.mass (T.fracMin k) (pth T l i)
def Oc (k : ℕ) (T : WTree) (l : ℕ) (t : ℕ) : ℝ := m0 k T l (t + 1) - m0 k T l t
def ddc (T : WTree) (l : ℕ) (t : ℕ) : ℝ := if pth T l t = T.root then 1 else T.len (pth T l t)
def Apc (k : ℕ) (T : WTree) (l : ℕ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), ddc T l i * m0 k T l i ^ eps k
abbrev MMc (k : ℕ) (T : WTree) (l m : ℕ) (L : ℝ) (t : ℕ) : ℝ :=
  Alg.MM (eps k) (Oc k T l) (Apc k T l) (ddc T l) m (k : ℝ) L t
abbrev lamc (k : ℕ) (T : WTree) (l m : ℕ) (L : ℝ) (t : ℕ) : ℝ :=
  Alg.lam (eps k) (Oc k T l) (Apc k T l) (ddc T l) m (k : ℝ) L t
abbrev GGc (k : ℕ) (T : WTree) (l m : ℕ) (L : ℝ) (t : ℕ) : ℝ :=
  Alg.GG (eps k) (Oc k T l) (Apc k T l) (ddc T l) m (k : ℝ) L t
def Yc (k : ℕ) (T : WTree) (l m : ℕ) (L : ℝ) (v : ℕ) : ℝ :=
  if v = l then MMc k T l m L 0 else lamc k T l m L (lev T l v - 1) * T.fracMin k v
section
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) (D : DepthData T) {l : ℕ}
  (hl : l ∈ T.leaves)
include hk hT in
theorem y0_nonneg (v : ℕ) : 0 ≤ T.fracMin k v :=
  (Aux.fracMin_static k hk T hT).1.1.2.1 v
include hk hT in
theorem y0_zero (v : ℕ) (hv : v ∉ T.leaves) : T.fracMin k v = 0 :=
  (Aux.fracMin_static k hk T hT).1.1.1 v hv
include hk hT in
theorem y0_pos {v : ℕ} (hv : v ∈ T.leaves) : 0 < T.fracMin k v :=
  (Aux.fracMin_static k hk T hT).2.2.1 v hv
include hk hT in
theorem mass0_nonneg (u : ℕ) : 0 ≤ T.mass (T.fracMin k) u :=
  Finset.sum_nonneg fun v _ => y0_nonneg hk hT v
include D hl in
theorem ddc_pos (t : ℕ) : 0 < ddc T l t := by
  unfold ddc; split_ifs with h
  · norm_num
  · exact D.len_pos _ (D.pth_mem hl t) h
include D hl in
theorem ddc_eq {i : ℕ} (hi : i < D.dep l) : ddc T l i = T.len (pth T l i) := by
  rw [ddc, if_neg (D.pth_ne_root hl i hi)]
theorem mass_pth_succ (g : ℕ → ℝ) (t : ℕ) :
    T.mass g (pth T l (t + 1)) = T.mass g (pth T l t) +
      ∑ v ∈ T.V.filter (fun v => T.Desc v (pth T l (t + 1)) ∧ ¬ T.Desc v (pth T l t)), g v := by
  unfold WTree.mass
  rw [← Finset.sum_filter_add_sum_filter_not (T.V.filter (fun v => T.Desc v (pth T l (t + 1))))
    (fun v => T.Desc v (pth T l t)), Finset.filter_filter, Finset.filter_filter]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, _, h⟩; exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩; exact ⟨hv, desc_trans h (DepthData.desc_pth_le (Nat.le_succ t)), h⟩
include hk hT in
theorem O_nonneg (t : ℕ) : 0 ≤ Oc k T l t := by
  unfold Oc m0
  rw [mass_pth_succ, add_sub_cancel_left]
  exact Finset.sum_nonneg fun v _ => y0_nonneg hk hT v
include hk hT D hl in
theorem Ap_nonneg (t : ℕ) : 0 ≤ Apc k T l t :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (ddc_pos D hl i).le (Real.rpow_nonneg (mass0_nonneg hk hT _) _)
include hk hT D hl in
theorem Ap_pos (t : ℕ) : 0 < Apc k T l t := by
  have h0 : 0 < ddc T l 0 * m0 k T l 0 ^ eps k := by
    apply mul_pos (ddc_pos D hl 0)
    apply Real.rpow_pos_of_pos
    unfold m0; rw [DepthData.pth_zero, D.mass_leaf hl]; exact y0_pos hk hT hl
  have := Finset.single_le_sum (f := fun i => ddc T l i * m0 k T l i ^ eps k)
    (fun i _ => mul_nonneg (ddc_pos D hl i).le (Real.rpow_nonneg (mass0_nonneg hk hT _) _))
    (Finset.mem_range.mpr (Nat.succ_pos t))
  unfold Apc; linarith
include hk in
theorem k_pos : (0 : ℝ) < k := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith
include hk hT D hl in
theorem mass_Y_pth {L : ℝ} (hL : 0 < L) (t : ℕ) (ht : t ≤ D.dep l) :
    T.mass (Yc k T l (D.dep l) L) (pth T l t) = MMc k T l (D.dep l) L t := by
  induction t with
  | zero => rw [DepthData.pth_zero, D.mass_leaf hl]; simp [Yc]
  | succ t ih =>
    have hlo := Alg.lam_O (m := D.dep l) (eps_pos k hk) (O_nonneg (l := l) hk hT)
      (Ap_nonneg hk hT D hl) (ddc_pos D hl) (k_pos hk) hL (show t < D.dep l by omega)
    rw [mass_pth_succ, ih (by omega),
      show MMc k T l (D.dep l) L (t + 1) = MMc k T l (D.dep l) L t +
        lamc k T l (D.dep l) L t * Oc k T l t from hlo]
    congr 1
    rw [Oc, m0, m0, mass_pth_succ (T.fracMin k) t, add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [Finset.mem_filter] at hv
    obtain ⟨hvV, h1, h2⟩ := hv
    have hvl : v ≠ l := by
      rintro rfl; exact h2 (DepthData.desc_pth_le (Nat.zero_le t))
    have hlev : lev T l v = t + 1 := by
      have a := (D.lev_le_iff hl hvV (t + 1)).mpr h1
      have b : ¬ lev T l v ≤ t := fun h => h2 ((D.lev_le_iff hl hvV t).mp h)
      omega
    simp [Yc, hvl, hlev]
include D hl in
theorem mass_Y_off (L : ℝ) {u t : ℕ} (hu : u ∈ T.V) (hlev : lev T l u = t + 1)
    (hne : u ≠ pth T l (t + 1)) :
    T.mass (Yc k T l (D.dep l) L) u = lamc k T l (D.dep l) L t * T.mass (T.fracMin k) u := by
  unfold WTree.mass; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v hv
  simp only [Finset.mem_filter] at hv
  have hv' := D.offpath_lev hl hu hlev hne hv.1 hv.2
  have hvl : v ≠ l := fun h => by have := (D.lev_eq_zero_iff hl hv.1).mpr h; omega
  simp [Yc, hvl, hv']
include D hl in
theorem path_sum_pth (f : ℕ → ℝ) (a : ℕ) (ha : a ≤ D.dep l) :
    ∑ u ∈ T.pathVerts (pth T l a) T.root, f u = ∑ i ∈ Finset.Ico a (D.dep l), f (pth T l i) := by
  rw [D.pathVerts_pth hl a ha, Finset.sum_image]
  intro i hi j hj h
  simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
  exact D.pth_inj hl (by omega) (by omega) h
include D hl in
theorem len_pth (L : ℝ) {i : ℕ} (hi : i < D.dep l) :
    (T.setLen l L).len (pth T l i) = Alg.dl (ddc T l) L i := by
  rw [sl_len]
  cases i with
  | zero => simp [DepthData.pth_zero, Alg.dl]
  | succ j =>
    have hne : pth T l (j + 1) ≠ l := fun h => by
      have := D.pth_inj hl (le_of_lt hi) (Nat.zero_le _) (h.trans (DepthData.pth_zero).symm); omega
    rw [if_neg hne]; show _ = ddc T l (j + 1); rw [ddc_eq D hl hi]
include hk hT D hl in
theorem tail_eq {L : ℝ} (hL : 0 < L) (a : ℕ) :
    ∑ i ∈ Finset.Ico a (D.dep l), (T.setLen l L).len (pth T l i) *
        T.mass (Yc k T l (D.dep l) L) (pth T l i) ^ eps k =
      ∑ i ∈ Finset.Ico a (D.dep l), Alg.dl (ddc T l) L i * MMc k T l (D.dep l) L i ^ eps k := by
  apply Finset.sum_congr rfl
  intro i hi; simp only [Finset.mem_Ico] at hi
  rw [len_pth D hl L hi.2, mass_Y_pth hk hT D hl hL i hi.2.le]
include hk hT D hl in
theorem A_eq {ℓ t : ℕ} (hℓ : ℓ ∈ T.leaves) (hlev : lev T l ℓ = t + 1) :
    ∑ u ∈ T.pathVerts ℓ (pth T l (t + 1)), T.len u * T.mass (T.fracMin k) u ^ eps k =
      Apc k T l t := by
  have hFO := (Aux.fracMin_static k hk T hT).2.2.2.1
  have h1 := hFO ℓ hℓ
  have h2 := hFO l hl
  have hℓV := leaves_sub hℓ
  have htm : t + 1 ≤ D.dep l := hlev ▸ D.lev_le_dep hl hℓV
  have hℓP : T.Desc ℓ (pth T l (t + 1)) := hlev ▸ D.lev_spec hl hℓV
  obtain ⟨hs, hd⟩ := D.pathVerts_split hℓV hℓP (D.desc_root (D.pth_mem hl (t + 1)))
  rw [hs, Finset.sum_union hd, path_sum_pth D hl _ (t + 1) htm] at h1
  rw [show T.pathVerts l T.root = T.pathVerts (pth T l 0) T.root from rfl,
    path_sum_pth D hl _ 0 (Nat.zero_le _), ← Finset.range_eq_Ico,
    ← Finset.sum_range_add_sum_Ico _ htm] at h2
  have h3 : ∑ i ∈ Finset.range (t + 1), T.len (pth T l i) * T.mass (T.fracMin k) (pth T l i) ^ eps k
      = Apc k T l t := by
    unfold Apc m0; apply Finset.sum_congr rfl
    intro i hi; simp only [Finset.mem_range] at hi
    rw [ddc_eq D hl (by omega)]
  linarith
include hk hT D hl in
theorem FO_Y {L : ℝ} (hL : 0 < L) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    ∑ u ∈ T.pathVerts ℓ T.root, (T.setLen l L).len u * T.mass (Yc k T l (D.dep l) L) u ^ eps k =
      GGc k T l (D.dep l) L (D.dep l) := by
  have hε := eps_pos k hk
  have hO := O_nonneg (l := l) hk hT
  have hAp := Ap_nonneg hk hT D hl
  have hdd := ddc_pos D hl
  have hkr := k_pos hk
  by_cases hℓl : ℓ = l
  · subst hℓl
    rw [show T.pathVerts ℓ T.root = T.pathVerts (pth T ℓ 0) T.root from rfl,
      path_sum_pth D hl _ 0 (Nat.zero_le _), tail_eq hk hT D hl hL 0]
    have := Alg.GG_tele (m := D.dep ℓ) hε hO hAp hdd hkr hL (D.dep ℓ) 0 (by omega)
    rw [Alg.GG_zero] at this; linarith
  · have hℓV := leaves_sub hℓ
    obtain ⟨t, hlev⟩ : ∃ t, lev T l ℓ = t + 1 := by
      have : lev T l ℓ ≠ 0 := fun h => hℓl ((D.lev_eq_zero_iff hl hℓV).mp h)
      exact ⟨lev T l ℓ - 1, by omega⟩
    have htm : t + 1 ≤ D.dep l := hlev ▸ D.lev_le_dep hl hℓV
    have hℓP : T.Desc ℓ (pth T l (t + 1)) := hlev ▸ D.lev_spec hl hℓV
    obtain ⟨hs, hd⟩ := D.pathVerts_split hℓV hℓP (D.desc_root (D.pth_mem hl (t + 1)))
    rw [hs, Finset.sum_union hd, path_sum_pth D hl _ (t + 1) htm, tail_eq hk hT D hl hL (t + 1)]
    have hlam := Alg.lam_nonneg (m := D.dep l) hε hO hAp hdd hkr hL t
    have hfirst : ∑ u ∈ T.pathVerts ℓ (pth T l (t + 1)),
        (T.setLen l L).len u * T.mass (Yc k T l (D.dep l) L) u ^ eps k =
        lamc k T l (D.dep l) L t ^ eps k * Apc k T l t := by
      rw [← A_eq hk hT D hl hℓ hlev, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [WTree.pathVerts, Finset.mem_filter] at hu
      obtain ⟨huV, hℓu, huP, hne⟩ := hu
      have hlu : lev T l u = t + 1 := by
        have a := DepthData.lev_min (l := l) huP
        have b : ¬ lev T l u ≤ t := fun h =>
          by have := DepthData.lev_min (l := l) (desc_trans hℓu ((D.lev_le_iff hl huV t).mp h)); omega
        omega
      have hul : u ≠ l := fun h => by have := (D.lev_eq_zero_iff hl huV).mpr h; omega
      rw [sl_len, if_neg hul, mass_Y_off D hl L huV hlu hne,
        Real.mul_rpow hlam (mass0_nonneg hk hT u)]
      ring
    rw [hfirst, Alg.lam_A hε hO hAp hdd hkr hL t (Ap_pos hk hT D hl t)]
    exact Alg.GG_tele (m := D.dep l) hε hO hAp hdd hkr hL (D.dep l - (t + 1)) (t + 1) (by omega)
include hk hT D hl in
theorem Y_eq {L : ℝ} (hL : 0 < L) :
    Yc k T l (D.dep l) L = (T.setLen l L).fracMin k := by
  have hε := eps_pos k hk
  have hO := O_nonneg (l := l) hk hT
  have hAp := Ap_nonneg hk hT D hl
  have hdd := ddc_pos D hl
  have hkr := k_pos hk
  have hzero : ∀ v, v ∉ T.leaves → Yc k T l (D.dep l) L v = 0 := by
    intro v hv
    have hvl : v ≠ l := fun h => hv (h ▸ hl)
    simp [Yc, hvl, y0_zero hk hT v hv]
  apply (Aux.fracMin_static k hk _ (setLen_game hT l hL)).2.2.2.2
  · refine ⟨hzero, ?_, ?_⟩
    · intro v
      unfold Yc; split_ifs
      · exact (Alg.MM_pos (m := D.dep l) hε hO hAp hdd hkr hL 0).le
      · exact mul_nonneg (Alg.lam_nonneg hε hO hAp hdd hkr hL _) (y0_nonneg hk hT v)
    · rw [sl_leaves, ← D.mass_root _ hzero, ← D.pth_dep hl,
        mass_Y_pth hk hT D hl hL _ le_rfl]
      exact Alg.MM_m _
  · intro ℓ hℓ
    rw [sl_leaves] at hℓ
    unfold Yc; split_ifs with h
    · exact Alg.MM_pos (m := D.dep l) hε hO hAp hdd hkr hL 0
    · exact mul_pos (Alg.lam_pos hε hO hAp hdd hkr hL _ (Ap_pos hk hT D hl _)) (y0_pos hk hT hℓ)
  · exact ⟨_, fun ℓ hℓ => FO_Y hk hT D hl hL hℓ⟩
end
theorem exists_Y (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) :
    ∃ Y : ℝ → ℕ → ℝ, (∀ L, 0 < L → (T.setLen l L).fracMin k = Y L) ∧
      ∀ v, DifferentiableAt ℝ (fun L => Y L v) (T.len l) := by
  obtain ⟨D⟩ := depthData hT
  have hL0 : 0 < T.len l := D.len_pos l (leaves_sub hl) hlr
  have hε := eps_pos k hk
  have hO := O_nonneg (l := l) hk hT
  have hAp := Ap_nonneg hk hT D hl
  have hdd := ddc_pos D hl
  refine ⟨Yc k T l (D.dep l), fun L hL => (Y_eq hk hT D hl hL).symm, fun v => ?_⟩
  unfold Yc
  by_cases hv : v = l
  · simp only [hv, if_true]
    exact Alg.diff_MM hε hO hAp hdd hL0 0
  · simp only [hv, if_false]
    exact (Alg.diff_lam hε hO hAp hdd hL0 _).mul_const _
end
end CollectiveTreeExploration.Async.DV


namespace CollectiveTreeExploration.Async.DV
open CollectiveTreeExploration.Async
open scoped BigOperators
open Classical
theorem swap_sum {T : WTree} (D : DepthData T) (f g : ℕ → ℝ) (hg : ∀ v, v ∉ T.leaves → g v = 0) :
    ∑ u ∈ T.V.erase T.root, f u * T.mass g u =
      ∑ ℓ ∈ T.leaves, g ℓ * ∑ u ∈ T.pathVerts ℓ T.root, f u := by
  have hp : ∀ v, T.pathVerts v T.root = (T.V.erase T.root).filter (fun u => T.Desc v u) := by
    intro v; ext u; simp only [WTree.pathVerts, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hu, h1, _, h3⟩; exact ⟨⟨h3, hu⟩, h1⟩
    · rintro ⟨⟨h3, hu⟩, h1⟩; exact ⟨hu, h1, D.desc_root hu, h3⟩
  have h1 : ∑ ℓ ∈ T.leaves, g ℓ * ∑ u ∈ T.pathVerts ℓ T.root, f u =
      ∑ v ∈ T.V, g v * ∑ u ∈ T.pathVerts v T.root, f u := by
    apply Finset.sum_subset (fun x hx => leaves_sub hx)
    intro x _ hx; rw [hg x hx, zero_mul]
  rw [h1]
  unfold WTree.mass
  simp_rw [hp, Finset.sum_filter, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _
  split_ifs <;> ring
theorem hasDerivAt_len (T : WTree) (l u : ℕ) (L₀ : ℝ) :
    HasDerivAt (fun L => (T.setLen l L).len u) (if u = l then 1 else 0) L₀ := by
  simp only [sl_len]
  by_cases h : u = l
  · simp only [h, if_true]; exact hasDerivAt_id' L₀
  · simp only [h, if_false]; exact hasDerivAt_const L₀ _
theorem mass_pos_path {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {ℓ u : ℕ}
    (hℓ : ℓ ∈ T.leaves) (hu : u ∈ T.pathVerts ℓ T.root) : 0 < T.mass (T.fracMin k) u := by
  simp only [WTree.pathVerts, Finset.mem_filter] at hu
  unfold WTree.mass
  have hmem : ℓ ∈ T.V.filter (fun v => T.Desc v u) := Finset.mem_filter.mpr ⟨leaves_sub hℓ, hu.2.1⟩
  exact lt_of_lt_of_le (y0_pos hk hT hℓ) (Finset.single_le_sum (fun v _ => y0_nonneg hk hT v) hmem)
theorem l_mem_path_iff {T : WTree} (D : DepthData T) {l ℓ : ℕ} (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) (hℓ : ℓ ∈ T.leaves) : l ∈ T.pathVerts ℓ T.root ↔ ℓ = l := by
  simp only [WTree.pathVerts, Finset.mem_filter]
  constructor
  · rintro ⟨_, h, _, _⟩; exact D.leaf_desc hl (leaves_sub hℓ) h
  · rintro rfl; exact ⟨leaves_sub hl, desc_refl _, D.desc_root (leaves_sub hl), hlr⟩
end CollectiveTreeExploration.Async.DV
open CollectiveTreeExploration.Async
open scoped BigOperators
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) :
    (∀ v : ℕ, HasDerivAt (fun L : ℝ => (T.setLen l L).fracMin k v) (T.ydot k l v) (T.len l)) ∧
    HasDerivAt (fun L : ℝ => (T.setLen l L).Phi k ((T.setLen l L).fracMin k))
      (T.fracMin k l ^ pexp k) (T.len l) ∧
    (∀ v : ℕ, v ∉ T.leaves → T.ydot k l v = 0) ∧
    ∑ ℓ ∈ T.leaves, T.ydot k l ℓ = 0 ∧
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root,
        eps k * (T.rho k u / T.mass (T.fracMin k) u) * T.mass (T.ydot k l) u +
        (if ℓ = l then T.fracMin k l ^ eps k else 0) = T.fracMin k l ^ pexp k / k) := by
  obtain ⟨D⟩ := DV.depthData hT
  have hL0 : 0 < T.len l := D.len_pos l (DV.leaves_sub hl) hlr
  obtain ⟨Y, hY, hYd⟩ := DV.exists_Y k hk T hT l hl hlr
  have hnhds : ∀ᶠ L in nhds (T.len l), 0 < L := eventually_gt_nhds hL0
  have hev : ∀ v, (fun L : ℝ => (T.setLen l L).fracMin k v) =ᶠ[nhds (T.len l)]
      (fun L => Y L v) := by
    intro v; filter_upwards [hnhds] with L hL; rw [hY L hL]
  have hfd : ∀ v, HasDerivAt (fun L : ℝ => (T.setLen l L).fracMin k v) (T.ydot k l v)
      (T.len l) := by
    intro v
    rw [(hev v).hasDerivAt_iff, WTree.ydot, (hev v).deriv_eq]
    exact (hYd v).hasDerivAt
  have hf0 : (T.setLen l (T.len l)).fracMin k = T.fracMin k := by rw [DV.setLen_self]
  have hst := Aux.fracMin_static k hk T hT
  have hstL := fun (L : ℝ) (hL : 0 < L) => Aux.fracMin_static k hk _ (DV.setLen_game hT l hL)
  have h3 : ∀ v, v ∉ T.leaves → T.ydot k l v = 0 := by
    intro v hv
    have hev0 : (fun L : ℝ => (T.setLen l L).fracMin k v) =ᶠ[nhds (T.len l)]
        (fun _ => (0:ℝ)) := by
      filter_upwards [hnhds] with L hL
      exact (hstL L hL).1.1.1 v hv
    exact (hfd v).unique ((hev0.hasDerivAt_iff).mpr (hasDerivAt_const _ _))
  have h4 : ∑ ℓ ∈ T.leaves, T.ydot k l ℓ = 0 := by
    have hs := HasDerivAt.fun_sum (u := T.leaves) (fun ℓ _ => hfd ℓ)
    have hevk : (fun L : ℝ => ∑ ℓ ∈ T.leaves, (T.setLen l L).fracMin k ℓ) =ᶠ[nhds (T.len l)]
        (fun _ => (k:ℝ)) := by
      filter_upwards [hnhds] with L hL
      exact (hstL L hL).1.1.2.2
    exact hs.unique ((hevk.hasDerivAt_iff).mpr (hasDerivAt_const _ _))
  have hm : ∀ u, HasDerivAt (fun L : ℝ => T.mass ((T.setLen l L).fracMin k) u)
      (T.mass (T.ydot k l) u) (T.len l) := by
    intro u; unfold WTree.mass; exact HasDerivAt.fun_sum (fun v _ => hfd v)
  have hpe : pexp k - 1 = eps k := by unfold pexp; ring
  have hε := DV.eps_pos k hk
  have hp1 : (1:ℝ) ≤ pexp k := by unfold pexp; linarith
  have hlenv : ∀ u, (T.setLen l (T.len l)).len u = T.len u := by
    intro u; rw [DV.setLen_self]
  have hterm : ∀ u, HasDerivAt
      (fun L : ℝ => (T.setLen l L).len u * T.mass ((T.setLen l L).fracMin k) u ^ pexp k)
      ((if u = l then 1 else 0) * T.mass (T.fracMin k) u ^ pexp k +
        T.len u * (T.mass (T.ydot k l) u * pexp k * T.mass (T.fracMin k) u ^ (pexp k - 1)))
      (T.len l) := by
    intro u
    have h := (DV.hasDerivAt_len T l u (T.len l)).mul ((hm u).rpow_const (p := pexp k) (Or.inr hp1))
    rw [hf0, hlenv] at h
    exact h
  have hPhi : HasDerivAt (fun L : ℝ => (T.setLen l L).Phi k ((T.setLen l L).fracMin k))
      (∑ u ∈ T.V.erase T.root, ((if u = l then 1 else 0) * T.mass (T.fracMin k) u ^ pexp k +
        T.len u * (T.mass (T.ydot k l) u * pexp k * T.mass (T.fracMin k) u ^ (pexp k - 1))))
      (T.len l) := by
    unfold WTree.Phi
    simp only [DV.sl_V, DV.sl_root, DV.sl_mass]
    exact HasDerivAt.fun_sum (u := T.V.erase T.root) (fun u _ => hterm u)
  have hsecond : ∑ u ∈ T.V.erase T.root, T.len u * (T.mass (T.ydot k l) u * pexp k *
      T.mass (T.fracMin k) u ^ (pexp k - 1)) = 0 := by
    rw [hpe]
    have hsw := DV.swap_sum D (fun u => T.len u * T.mass (T.fracMin k) u ^ eps k) (T.ydot k l) h3
    have e : ∑ u ∈ T.V.erase T.root, T.len u * (T.mass (T.ydot k l) u * pexp k *
        T.mass (T.fracMin k) u ^ eps k) = pexp k * ∑ u ∈ T.V.erase T.root,
          (T.len u * T.mass (T.fracMin k) u ^ eps k) * T.mass (T.ydot k l) u := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
    rw [e, hsw]
    have e2 : ∑ ℓ ∈ T.leaves, T.ydot k l ℓ * ∑ u ∈ T.pathVerts ℓ T.root,
        T.len u * T.mass (T.fracMin k) u ^ eps k =
        ∑ ℓ ∈ T.leaves, T.ydot k l ℓ * (T.Phi k (T.fracMin k) / k) :=
      Finset.sum_congr rfl (fun ℓ hℓ => by rw [hst.2.2.2.1 ℓ hℓ])
    rw [e2, ← Finset.sum_mul, h4]; ring
  have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.mpr ⟨hlr, DV.leaves_sub hl⟩
  have hml : T.mass (T.fracMin k) l = T.fracMin k l := D.mass_leaf hl _
  have h2 : HasDerivAt (fun L : ℝ => (T.setLen l L).Phi k ((T.setLen l L).fracMin k))
      (T.fracMin k l ^ pexp k) (T.len l) := by
    apply hPhi.congr_deriv
    rw [Finset.sum_add_distrib, hsecond, add_zero]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos hlV, hml]
  refine ⟨hfd, h2, h3, h4, ?_⟩
  intro ℓ hℓ
  have hF1 : HasDerivAt
      (fun L : ℝ => ∑ u ∈ T.pathVerts ℓ T.root,
        (T.setLen l L).len u * T.mass ((T.setLen l L).fracMin k) u ^ eps k)
      (∑ u ∈ T.pathVerts ℓ T.root, ((if u = l then 1 else 0) * T.mass (T.fracMin k) u ^ eps k +
        T.len u * (T.mass (T.ydot k l) u * eps k * T.mass (T.fracMin k) u ^ (eps k - 1))))
      (T.len l) := by
    apply HasDerivAt.fun_sum
    intro u hu
    have hne : T.mass ((T.setLen l (T.len l)).fracMin k) u ≠ 0 := by
      rw [hf0]; exact (DV.mass_pos_path hk hT hℓ hu).ne'
    have h := (DV.hasDerivAt_len T l u (T.len l)).mul ((hm u).rpow_const (p := eps k) (Or.inl hne))
    rw [hf0, hlenv] at h
    exact h
  have hevF : (fun L : ℝ => ∑ u ∈ T.pathVerts ℓ T.root,
        (T.setLen l L).len u * T.mass ((T.setLen l L).fracMin k) u ^ eps k) =ᶠ[nhds (T.len l)]
      (fun L : ℝ => (T.setLen l L).Phi k ((T.setLen l L).fracMin k) / k) := by
    filter_upwards [hnhds] with L hL
    exact (hstL L hL).2.2.2.1 ℓ hℓ
  have hF2 := (hevF.hasDerivAt_iff).mpr (h2.div_const (k : ℝ))
  have heq := hF1.unique hF2
  rw [← heq, Finset.sum_add_distrib]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  have hif : (if l ∈ T.pathVerts ℓ T.root then T.mass (T.fracMin k) l ^ eps k else 0) =
      (if ℓ = l then T.fracMin k l ^ eps k else 0) := by
    by_cases h : ℓ = l
    · rw [if_pos ((DV.l_mem_path_iff D hl hlr hℓ).mpr h), if_pos h, hml]
    · rw [if_neg (fun h' => h ((DV.l_mem_path_iff D hl hlr hℓ).mp h')), if_neg h]
  rw [hif, add_comm (∑ u ∈ T.pathVerts ℓ T.root, _)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hmu := DV.mass_pos_path hk hT hℓ hu
  rw [Real.rpow_sub_one hmu.ne']
  unfold WTree.rho
  ring
