-- Prove2me | solution 1 for CoupledMinMaxHardness.proposition_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:20:07.473854+00:00
-- url     : https://prove2.me/submissions/31be858e-34dc-402f-9a26-78af4ee330d2

import Mathlib
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSH

theorem nrm_eq {d : ℕ} (u : Fin d → ℝ) :
    nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [sq_abs]

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm_add_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_sub_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem nrm_neg {d : ℕ} (u : Fin d → ℝ) : nrm (-u) = nrm u := by
  unfold nrm; simp

theorem nrm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) = nrm (v - u) := by
  rw [← neg_sub, nrm_neg]

theorem nrm_smul {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : nrm (a • u) = |a| * nrm u := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_nrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm u := by
  unfold nrm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem nrm_eq_zero {d : ℕ} (u : Fin d → ℝ) (h : nrm u = 0) : u = 0 := by
  rw [nrm_eq, norm_eq_zero] at h
  have := congrArg (WithLp.ofLp) h
  simpa using this

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nrm_cube_sub_le {d : ℕ} (u v : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (u - v) ≤ Real.sqrt d := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  have : ∀ i, (u - v) i ^ 2 ≤ 1 := by
    intro i
    have b1 := hu.1 i; have b2 := hu.2 i; have b3 := hv.1 i; have b4 := hv.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
    simp only [Pi.sub_apply]; nlinarith
  calc ∑ i, (u - v) i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

end CoupledMinMaxHardness.MSH


open scoped Matrix
open Filter Topology

namespace CoupledMinMaxHardness.MSB2K
open CoupledMinMaxHardness.MSH

theorem continuous_nrm {d : ℕ} : Continuous (fun u : Fin d → ℝ => nrm u) :=
  Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2)

theorem tendsto_nrm_sub {d : ℕ} (Z : ℕ → Fin d → ℝ) (Z0 : Fin d → ℝ)
    (h : Tendsto Z atTop (𝓝 Z0)) : Tendsto (fun n => nrm (Z n - Z0)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Z n - Z0) atTop (𝓝 (Z0 - Z0)) := h.sub tendsto_const_nhds
  rw [sub_self] at h1
  have := (continuous_nrm (d := d)).tendsto 0 |>.comp h1
  have h0 : nrm (0 : Fin d → ℝ) = 0 := by simp [nrm]
  rwa [h0] at this

theorem continuous_mulVec_i {d n : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    Continuous (fun w : Fin d → ℝ => (M *ᵥ w) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem tendsto_A {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hA : P.ALipschitz L)
    (Z W : ℕ → Fin d → ℝ) (Z0 W0 : Fin d → ℝ) (hZ : ∀ k, Z k ∈ cube d) (hW : ∀ k, W k ∈ cube d)
    (hZ0 : Z0 ∈ cube d) (hZt : Tendsto Z atTop (𝓝 Z0)) (hWt : Tendsto W atTop (𝓝 W0))
    (i : Fin n) :
    Tendsto (fun k => (P.A (Z k) *ᵥ W k) i) atTop (𝓝 ((P.A Z0 *ᵥ W0) i)) := by
  have hc : Tendsto (fun k => (P.A Z0 *ᵥ W k) i) atTop (𝓝 ((P.A Z0 *ᵥ W0) i)) :=
    (continuous_mulVec_i (P.A Z0) i).tendsto W0 |>.comp hWt
  rw [tendsto_iff_dist_tendsto_zero] at hc ⊢
  have hz := tendsto_nrm_sub Z Z0 hZt
  have hsum : Tendsto (fun k => L * nrm (Z k - Z0) + dist ((P.A Z0 *ᵥ W k) i) ((P.A Z0 *ᵥ W0) i))
      atTop (𝓝 (L * 0 + 0)) := (hz.const_mul L).add hc
  rw [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  rw [Real.dist_eq, Real.dist_eq]
  have e1 := abs_le_nrm (P.A (Z k) *ᵥ W k - P.A Z0 *ᵥ W k) i
  have e2 := hA (W k) (hW k) (Z k) (hZ k) Z0 hZ0
  simp only [Pi.sub_apply] at e1
  calc |(P.A (Z k) *ᵥ W k) i - (P.A Z0 *ᵥ W0) i|
      ≤ |(P.A (Z k) *ᵥ W k) i - (P.A Z0 *ᵥ W k) i| + |(P.A Z0 *ᵥ W k) i - (P.A Z0 *ᵥ W0) i| :=
        abs_sub_le _ _ _
    _ ≤ L * nrm (Z k - Z0) + |(P.A Z0 *ᵥ W k) i - (P.A Z0 *ᵥ W0) i| := by linarith

theorem tendsto_b {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hb : P.bLipschitz L)
    (Z : ℕ → Fin d → ℝ) (Z0 : Fin d → ℝ) (hZ : ∀ k, Z k ∈ cube d)
    (hZ0 : Z0 ∈ cube d) (hZt : Tendsto Z atTop (𝓝 Z0)) (i : Fin n) :
    Tendsto (fun k => P.b (Z k) i) atTop (𝓝 (P.b Z0 i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := (tendsto_nrm_sub Z Z0 hZt).const_mul L
  rw [mul_zero] at hz
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hz
  rw [Real.dist_eq]
  have e1 := abs_le_nrm (P.b (Z k) - P.b Z0) i
  have e2 := hb (Z k) (hZ k) Z0 hZ0
  simp only [Pi.sub_apply] at e1
  linarith

theorem Q_closed {d n : ℕ} (P : QVIFun d n) (z : Fin d → ℝ) : IsCompact (P.Q 0 z) := by
  have : P.Q 0 z = cube d ∩ ⋂ i, {w | (P.A z *ᵥ w) i ≤ P.b z i + 0} := by
    ext w; simp [QVIFun.Q]
  rw [this]
  exact (isCompact_Icc).inter_right (isClosed_iInter fun i =>
    isClosed_le (continuous_mulVec_i _ i) continuous_const)

theorem Q_convex {d n : ℕ} (P : QVIFun d n) (z : Fin d → ℝ) : Convex ℝ (P.Q 0 z) := by
  intro u hu v hv a b ha hb hab
  refine ⟨(convex_Icc (0 : Fin d → ℝ) 1) hu.1 hv.1 ha hb hab, fun i => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hu.2 i) ha
  have h2 := mul_le_mul_of_nonneg_left (hv.2 i) hb
  have : P.b z i + 0 = (a + b) * (P.b z i + 0) := by rw [hab, one_mul]
  nlinarith

theorem convex_image_toLp {d : ℕ} (C : Set (Fin d → ℝ)) (hC : Convex ℝ C) :
    Convex ℝ ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' C) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  exact ⟨a • u + b • v, hC hu hv ha hb hab, by simp [WithLp.toLp_add, WithLp.toLp_smul]⟩

theorem kakutani_Q {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hP : P.KakutaniPromise L) :
    ∃ z, P.IsFixed 0 z := by
  obtain ⟨hA, hb, hne⟩ := hP
  set e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 with he
  have hec : Continuous e := PiLp.continuous_toLp 2 _
  have hoc : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    PiLp.continuous_ofLp 2 _
  have hcube : IsCompact (cube d) := isCompact_Icc
  have hS : IsCompact (e '' cube d) := hcube.image hec
  have h0 : (0 : Fin d → ℝ) ∈ cube d := ⟨le_refl _, zero_le_one⟩
  obtain ⟨x0, hx0S, hx0⟩ := Kakutani1941.FixedPoint.kakutani_fixed_point (S := e '' cube d)
    hS.isBounded hS.isClosed (convex_image_toLp _ (convex_Icc 0 1)) ⟨e 0, 0, h0, rfl⟩
    (fun x => e '' P.Q 0 (WithLp.ofLp x))
    (fun x _ => ⟨Set.image_mono fun w hw => hw.1, ((Q_closed P _).image hec).isClosed,
      convex_image_toLp _ (Q_convex P _)⟩)
    (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw⟩ := hne (WithLp.ofLp (e u)) (by simpa [he] using hu)
      exact ⟨e w, w, hw, rfl⟩)
    (by
      intro xs ys x0 y0 hxs hx0 hxt hys hyt
      have hZ : ∀ k, WithLp.ofLp (xs k) ∈ cube d := fun k => by
        obtain ⟨u, hu, hue⟩ := hxs k; rw [← hue]; simpa [he] using hu
      have hZ0 : WithLp.ofLp x0 ∈ cube d := by
        obtain ⟨u, hu, hue⟩ := hx0; rw [← hue]; simpa [he] using hu
      have hW : ∀ k, WithLp.ofLp (ys k) ∈ P.Q 0 (WithLp.ofLp (xs k)) := fun k => by
        obtain ⟨u, hu, hue⟩ := hys k; rw [← hue]; simpa [he] using hu
      have hZt := (hoc.tendsto x0).comp hxt
      have hWt := (hoc.tendsto y0).comp hyt
      refine ⟨WithLp.ofLp y0, ⟨?_, fun i => ?_⟩, by simp [he]⟩
      · exact isClosed_Icc.mem_of_tendsto hWt (Eventually.of_forall fun k => (hW k).1)
      · have hAt := tendsto_A P L hA (fun k => WithLp.ofLp (xs k)) (fun k => WithLp.ofLp (ys k))
          _ _ hZ (fun k => (hW k).1) hZ0 hZt hWt i
        have hbt := tendsto_b P L hb (fun k => WithLp.ofLp (xs k)) _ hZ hZ0 hZt i
        have := le_of_tendsto_of_tendsto' hAt (hbt.add_const 0) fun k => (hW k).2 i
        exact this)
  obtain ⟨w, hw, hwe⟩ := hx0
  refine ⟨w, ?_⟩
  have : WithLp.ofLp x0 = w := by rw [← hwe]
  rw [this] at hw
  exact hw

end CoupledMinMaxHardness.MSB2K


open scoped Matrix

namespace CoupledMinMaxHardness.MSB2I
open CoupledMinMaxHardness.MSH

theorem encNat_len (n : ℕ) : 1 ≤ (encNat n).length := by simp [encNat]

theorem encCircuit_len (C : ACircuit) : 2 ≤ (encCircuit C).length := by
  have h1 := encNat_len C.gates.length
  have h2 := encNat_len C.outputs.length
  simp only [encCircuit, encList, List.length_append]
  omega

theorem nrm1 (u : Fin 1 → ℝ) : nrm u = |u 0| := by
  simp [nrm, Real.sqrt_sq_eq_abs]

theorem cube1 (x : Fin 1 → ℝ) (hx : x ∈ cube 1) : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨hx.1 0, hx.2 0⟩

theorem const_mem_cube (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : (fun _ : Fin 1 => c) ∈ cube 1 :=
  ⟨fun _ => h0, fun _ => h1⟩

/-! ### Clause 1: a QuasiVI instance with `ν = 0` and no solution. -/

abbrev I1 : QVIInst where
  d := 1
  n := 1
  F := ⟨[.const (-1)], [0]⟩
  A := ⟨[.input 0], [0]⟩
  b := ⟨[.const 0], [0]⟩
  G := 1
  L := 1
  ε := 1 / 2
  ν := 0

theorem I1_F (z : Fin 1 → ℝ) (i : Fin 1) : I1.toFun.F z i = -1 := by
  fin_cases i; simp [QVIInst.toFun, I1, ACircuit.eval, ACircuit.values, Gate.eval]

theorem I1_A (z w : Fin I1.d → ℝ) (i : Fin I1.n) : (I1.toFun.A z *ᵥ w) i = z 0 * w 0 := by
  fin_cases i
  simp [QVIInst.toFun, I1, ACircuit.eval, ACircuit.values, Gate.eval, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    dotProduct, vecInput]

theorem I1_b (z : Fin 1 → ℝ) (i : Fin 1) : I1.toFun.b z i = 0 := by
  fin_cases i; simp [QVIInst.toFun, I1, ACircuit.eval, ACircuit.values, Gate.eval]

theorem I1_promised : I1.Promised := by
  refine ⟨⟨fun j => ?_, rfl, fun o ho => ?_⟩, ⟨fun j => ?_, rfl, fun o ho => ?_⟩,
    ⟨fun j => ?_, rfl, fun o ho => ?_⟩, by norm_num [I1], by norm_num [I1], by norm_num [I1],
    ?_, ?_, ?_, ?_⟩
  · fin_cases j; simp [I1, Gate.WF]
  · simp [I1] at ho; subst ho
    refine ⟨by simp [I1], ?_⟩
    have := encCircuit_len I1.F
    simp [ACircuit.mulDepths, Gate.mulDepth, I1] at this ⊢; omega
  · fin_cases j; simp [I1, Gate.WF]
  · simp [I1] at ho; subst ho
    refine ⟨by simp [I1], ?_⟩
    have := encCircuit_len I1.A
    simp [ACircuit.mulDepths, Gate.mulDepth, I1] at this ⊢; omega
  · fin_cases j; simp [I1, Gate.WF]
  · simp [I1] at ho; subst ho
    refine ⟨by simp [I1], ?_⟩
    have := encCircuit_len I1.b
    simp [ACircuit.mulDepths, Gate.mulDepth, I1] at this ⊢; omega
  · intro z z'
    have : I1.toFun.F z - I1.toFun.F z' = 0 := by ext i; simp [I1_F]
    rw [this]; simp [nrm, I1]
  · intro z hz z1 _ z2 _
    rw [nrm1, nrm1]
    simp only [Pi.sub_apply]
    rw [I1_A, I1_A]
    obtain ⟨a, b⟩ := cube1 z hz
    rw [← sub_mul, abs_mul, abs_of_nonneg a]
    simp [I1]
    calc |z1 0 - z2 0| * z 0 ≤ |z1 0 - z2 0| * 1 := mul_le_mul_of_nonneg_left b (abs_nonneg _)
      _ = |z1 0 - z2 0| := mul_one _
  · intro z1 _ z2 _
    have : I1.toFun.b z1 - I1.toFun.b z2 = 0 := by ext i; simp [I1_b]
    rw [this]; simp [nrm, I1]
  · intro z _
    refine ⟨0, ⟨le_refl _, zero_le_one⟩, fun i => ?_⟩
    rw [I1_A, I1_b]; simp

theorem I1_nosol : ¬ ∃ z : Fin I1.d → ℝ, I1.toFun.IsSol I1.ε 0 z := by
  rintro ⟨z, ⟨hz, hzz⟩, hvi⟩
  have h1 := hzz 0
  rw [I1_A, I1_b] at h1
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0)]
  have hmem : (fun _ : Fin 1 => (1 : ℝ)) ∈ I1.toFun.Q 0 z := by
    refine ⟨const_mem_cube 1 zero_le_one le_rfl, fun i => ?_⟩
    rw [I1_A, I1_b, hz0]; simp
  have := hvi _ hmem
  simp [dot, I1_F, hz0, I1] at this
  norm_num at this

/-! ### Clause 5: a Kakutani instance whose fixed points are all irrational. -/

abbrev I5 : KakInst where
  d := 1
  n := 2
  A := ⟨[.const 1, .const (-1)], [0, 1]⟩
  b := ⟨[.input 0, .mul 0 0, .const 1, .scale (-1) 1, .add 2 3, .scale (-1) 4], [4, 5]⟩
  L := 3
  ν := 0

theorem I5_A (z w : Fin I5.d → ℝ) (i : Fin I5.n) :
    (I5.toFun.A z *ᵥ w) i = (if i = 0 then 1 else -1) * w 0 := by
  fin_cases i <;>
  simp [KakInst.toFun, I5, ACircuit.eval, ACircuit.values, Gate.eval, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    dotProduct]

theorem I5_b (z : Fin I5.d → ℝ) (i : Fin I5.n) :
    I5.toFun.b z i = (if i = 0 then 1 else -1) * (1 - z 0 ^ 2) := by
  fin_cases i <;>
  simp [KakInst.toFun, I5, ACircuit.eval, ACircuit.values, Gate.eval, vecInput] <;> ring

theorem I5_fixed (z : Fin I5.d → ℝ) : I5.toFun.IsFixed 0 z ↔ z ∈ cube 1 ∧ z 0 = 1 - z 0 ^ 2 := by
  constructor
  · rintro ⟨hz, h⟩
    have h0 := h 0; have h1 := h 1
    rw [I5_A, I5_b] at h0 h1
    simp at h0 h1
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i => ?_⟩
    rw [I5_A, I5_b]
    fin_cases i <;> simp <;> linarith

theorem I5_promised : I5.Promised := by
  refine ⟨⟨fun j => ?_, rfl, fun o ho => ?_⟩, ⟨fun j => ?_, rfl, fun o ho => ?_⟩,
    by norm_num [I5], by norm_num [I5], ?_, ?_, ?_⟩
  · fin_cases j <;> simp [I5, Gate.WF]
  · simp [I5] at ho
    have := encCircuit_len I5.A
    rcases ho with rfl | rfl <;>
    · refine ⟨by simp [I5], ?_⟩
      simp [ACircuit.mulDepths, Gate.mulDepth, I5] at this ⊢; omega
  · fin_cases j <;> simp [I5, Gate.WF]
  · simp [I5] at ho
    have := encCircuit_len I5.b
    rcases ho with rfl | rfl <;>
    · refine ⟨by simp [I5], ?_⟩
      simp [ACircuit.mulDepths, Gate.mulDepth, I5] at this ⊢; omega
  · intro z _ z1 _ z2 _
    have : I5.toFun.A z1 *ᵥ z - I5.toFun.A z2 *ᵥ z = 0 := by
      ext i; rw [Pi.sub_apply, I5_A, I5_A, sub_self]; rfl
    rw [this]
    have h0 : nrm (0 : Fin 2 → ℝ) = 0 := by simp [nrm]
    rw [h0]; exact mul_nonneg (by norm_num [I5]) (nrm_nonneg _)
  · intro z1 hz1 z2 hz2
    obtain ⟨a1, a2⟩ := cube1 z1 hz1; obtain ⟨b1, b2⟩ := cube1 z2 hz2
    rw [nrm1]
    simp only [nrm, Pi.sub_apply, I5_b, Fin.sum_univ_two]
    simp
    have hd : |z1 0 - z2 0| = Real.sqrt ((z1 0 - z2 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    rw [hd]
    rw [show (3 : ℝ) * Real.sqrt ((z1 0 - z2 0) ^ 2) = Real.sqrt (9 * (z1 0 - z2 0) ^ 2) by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9)]
      congr 1
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    have key : (z1 0 ^ 2 - z2 0 ^ 2) ^ 2 ≤ 4 * (z1 0 - z2 0) ^ 2 := by
      have e : (z1 0 ^ 2 - z2 0 ^ 2) ^ 2 = (z1 0 - z2 0) ^ 2 * (z1 0 + z2 0) ^ 2 := by ring
      rw [e]
      have : (z1 0 + z2 0) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (z1 0 - z2 0)]
    have e2 : (z2 0 ^ 2 - z1 0 ^ 2) ^ 2 = (z1 0 ^ 2 - z2 0 ^ 2) ^ 2 := by ring
    nlinarith [key, e2, sq_nonneg (z1 0 - z2 0)]
  · intro z hz
    obtain ⟨a1, a2⟩ := cube1 z hz
    refine ⟨fun _ => 1 - z 0 ^ 2, ⟨const_mem_cube _ (by nlinarith) (by nlinarith), fun i => ?_⟩⟩
    rw [I5_A, I5_b]
    fin_cases i <;> simp

theorem I5_exists : ∃ z, I5.toFun.IsFixed 0 z := by
  set s := Real.sqrt 5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : s < 3 := by
    rw [hs, show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun _ => (s - 1) / 2, (I5_fixed _).mpr ⟨const_mem_cube _ (by linarith) (by linarith), ?_⟩⟩
  nlinarith

theorem I5_irrational (z : Fin I5.d → ℝ) (hz : I5.toFun.IsFixed 0 z) :
    ∃ i, z i ∉ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨hc, h⟩ := (I5_fixed z).mp hz
  obtain ⟨a1, _⟩ := cube1 z hc
  refine ⟨0, ?_⟩
  rintro ⟨q, hq⟩
  have hirr : Irrational (Real.sqrt (5 : ℕ)) := Nat.Prime.irrational_sqrt (by norm_num)
  have hsq : Real.sqrt 5 = 2 * z 0 + 1 := by
    rw [show (5 : ℝ) = (2 * z 0 + 1) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by linarith)
  apply hirr
  refine ⟨2 * q + 1, ?_⟩
  push_cast
  rw [hq, hsq]

/-! ### Clauses 2, 3: LocalMinMax / GDA instances with `ν = 0` and no solution. -/

def p1 : RPiece 1 := ⟨fun _ _ => 0, fun _ => 1, fun _ => -1, 0⟩
def p2 : RPiece 1 := ⟨fun _ _ => 0, fun _ => -1, fun _ => 1, 0⟩
def p3 : RPiece 1 := ⟨fun _ _ => 1, fun _ => 0, fun _ => 0, 0⟩

abbrev C0 : MMCore where
  d := 1
  f := ⟨[.input 1], [0]⟩
  grad := ⟨[.const 0, .const 1], [0, 1]⟩
  g1 := [p1, p2]
  g2 := [p3]

theorem C0_f (x y : Fin 1 → ℝ) : C0.toFun.f x y = y 0 := by
  simp [MMCore.toFun, C0, ACircuit.eval, ACircuit.values, Gate.eval, joinInput]

theorem C0_gx (x y : Fin 1 → ℝ) : C0.toFun.gx x y = 0 := by
  ext i; fin_cases i; simp [MMCore.toFun, C0, ACircuit.eval, ACircuit.values, Gate.eval]

theorem C0_gy (x y : Fin 1 → ℝ) : C0.toFun.gy x y = fun _ => 1 := by
  ext i; fin_cases i; simp [MMCore.toFun, C0, ACircuit.eval, ACircuit.values, Gate.eval]

theorem C0_g1 (x y : Fin 1 → ℝ) : gval C0.c1 x y = max (x 0 - y 0) (-x 0 + y 0) := by
  simp [MMCore.c1, C0, gval, p1, p2, RPiece.toReal, BPiece.eval, dot, ratPt, Matrix.mulVec,
    dotProduct]
  ring_nf

theorem C0_g2 (x y : Fin 1 → ℝ) : gval C0.c2 x y = x 0 * y 0 := by
  simp [MMCore.c2, C0, gval, p3, RPiece.toReal, BPiece.eval, dot, ratPt, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    dotProduct]

theorem nrm2_1 (u v : Fin 1 → ℝ) : nrm2 u v = Real.sqrt (u 0 ^ 2 + v 0 ^ 2) := by
  simp [nrm2]

theorem C0_valid : C0.Valid 1 1 := by
  refine ⟨⟨fun j => ?_, rfl, fun o ho => ?_⟩, ⟨fun j => ?_, rfl, fun o ho => ?_⟩,
    ⟨by simp [MMCore.c1, C0], fun x hx y hy => ?_⟩, ⟨by simp [MMCore.c2, C0], fun x hx y hy => ?_⟩,
    ?_, ?_, ?_⟩
  · fin_cases j; simp [C0, Gate.WF]
  · simp [C0] at ho; subst ho
    have := encCircuit_len C0.f
    refine ⟨by simp [C0], ?_⟩
    simp [ACircuit.mulDepths, Gate.mulDepth, C0] at this ⊢; omega
  · fin_cases j <;> simp [C0, Gate.WF]
  · simp [C0] at ho
    have := encCircuit_len C0.grad
    rcases ho with rfl | rfl <;>
    · refine ⟨by simp [C0], ?_⟩
      simp [ACircuit.mulDepths, Gate.mulDepth, C0] at this ⊢; omega
  · obtain ⟨a1, a2⟩ := cube1 x hx; obtain ⟨b1, b2⟩ := cube1 y hy
    rw [C0_g1]; constructor
    · exact le_max_of_le_left (by linarith)
    · exact max_le (by linarith) (by linarith)
  · obtain ⟨a1, a2⟩ := cube1 x hx; obtain ⟨b1, b2⟩ := cube1 y hy
    rw [C0_g2]; constructor <;> nlinarith
  · intro x _ y _ x' _ y' _
    rw [C0_f, C0_f, nrm2_1, one_mul]
    apply Real.abs_le_sqrt
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x 0 - x' 0)]
  · intro x _ y _ x' _ y' _
    rw [C0_gx, C0_gx, C0_gy, C0_gy, sub_self, sub_self]
    simp [nrm2]
  · intro p _
    apply HasFDerivAt.hasFDerivWithinAt
    have hy := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) p.2).comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hfun : (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => C0.toFun.f q.1 q.2) =
        ((fun f : Fin 1 → ℝ => f 0) ∘ Prod.snd) := by
      funext q; simp [C0_f]
    rw [hfun]
    refine hy.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp [gradCLM, C0_gx, C0_gy]

theorem C0_indep : C0.Indep := by
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx => ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩⟩
  · rw [C0_g1]; simp
  · rw [C0_g2]; simp

theorem C0_feasible (x y : Fin 1 → ℝ) (hx : x ∈ cube 1) (hy : y ∈ cube 1)
    (h1 : gval C0.c1 x y ≤ 0) (h2 : gval C0.c2 x y ≤ 0) : x 0 = 0 ∧ y 0 = 0 := by
  rw [C0_g1] at h1; rw [C0_g2] at h2
  obtain ⟨a1, a2⟩ := cube1 x hx; obtain ⟨b1, b2⟩ := cube1 y hy
  have e1 := le_of_max_le_left h1; have e2 := le_of_max_le_right h1
  have : x 0 = y 0 := by linarith
  rw [this] at h2 ⊢
  have : y 0 = 0 := by nlinarith
  exact ⟨this, this⟩

abbrev I2 : LMMInst := { C0 with ε := 1 / 2, δ := 5 / 8, L := 1, G := 1, ν := 0 }

theorem I2_base : I2.Base := by
  refine ⟨by norm_num [I2], by norm_num [I2], by norm_num [I2], by norm_num [I2],
    by norm_num [I2], ?_, ?_⟩
  · have : I2.toMMCore = C0 := rfl
    rw [this]; norm_num [I2]; exact C0_valid
  · simp only [LocalRegime, I2]
    norm_num

theorem I2_nosol : ¬ ∃ x y : Fin I2.d → ℝ, I2.IsSol x y := by
  rintro ⟨x, y, hx, hy, h1, h2, _, hmax⟩
  have h1' : gval C0.c1 x y ≤ 0 := by simpa [I2] using h1
  have h2' : gval C0.c2 x y ≤ 0 := by simpa [I2] using h2
  obtain ⟨hx0, hy0⟩ := C0_feasible x y hx hy h1' h2'
  have hmem : (fun _ : Fin 1 => (5 / 8 : ℝ)) ∈ K2 I2.c2 I2.ν x := by
    refine ⟨const_mem_cube _ (by norm_num) (by norm_num), ?_⟩
    show gval C0.c2 x _ ≤ _
    rw [C0_g2, hx0]; (try norm_num [I2])
  have hd : nrm ((fun _ : Fin 1 => (5 / 8 : ℝ)) - y) ≤ I2.δ := by
    rw [nrm1]; simp [hy0, I2]; norm_num
  have := hmax _ hmem hd
  change C0.toFun.f x y ≥ C0.toFun.f x _ - _ at this
  rw [C0_f, C0_f, hy0] at this
  norm_num [I2] at this

abbrev I3 : GDAInst := { C0 with α := 1 / 2, L := 1, G := 1, ν := 0 }

theorem I3_base : I3.Base := by
  refine ⟨by norm_num [I3], by norm_num [I3], by norm_num [I3], by norm_num [I3], ?_⟩
  have : I3.toMMCore = C0 := rfl
  rw [this]; norm_num [I3]; exact C0_valid

theorem proj_self {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) (hv : v ∈ S) : proj S v = v := by
  classical
  have h : ∃ p, IsProj S v p := ⟨v, hv, fun q _ => by
    rw [sub_self]; simp [nrm]⟩
  unfold proj
  rw [dif_pos h]
  have hs := h.choose_spec
  have h0 := hs.2 v hv
  rw [sub_self] at h0
  have hz : nrm (0 : Fin d → ℝ) = 0 := by simp [nrm]
  rw [hz] at h0
  have := nrm_eq_zero _ (le_antisymm h0 (nrm_nonneg _))
  exact (sub_eq_zero.mp this).symm

theorem I3_nosol : ¬ ∃ x y : Fin I3.d → ℝ, I3.IsSol x y := by
  rintro ⟨x, y, hx, hy, h1, h2, hres⟩
  have h1' : gval C0.c1 x y ≤ 0 := by simpa [I3] using h1
  have h2' : gval C0.c2 x y ≤ 0 := by simpa [I3] using h2
  obtain ⟨hx0, hy0⟩ := C0_feasible x y hx hy h1' h2'
  have hmem : y + I3.toFun.gy x y ∈ K2 I3.c2 I3.ν x := by
    have : y + I3.toFun.gy x y = fun _ => 1 := by
      ext i; fin_cases i; show y 0 + C0.toFun.gy x y 0 = 1; rw [C0_gy, hy0]; simp
    rw [this]
    refine ⟨const_mem_cube 1 zero_le_one le_rfl, ?_⟩
    show gval C0.c2 x _ ≤ _
    rw [C0_g2, hx0]; (try norm_num [I3])
  have hp := proj_self _ _ hmem
  unfold gdaResidual gdaMap at hres
  simp only at hres
  rw [hp] at hres
  have hge : |(y - (y + I3.toFun.gy x y)) 0| ≤ nrm2 (x - proj (K1 I3.c1 I3.ν y) (x - I3.toFun.gx x y))
      (y - (y + I3.toFun.gy x y)) := by
    unfold nrm2; apply Real.abs_le_sqrt
    have := Finset.single_le_sum (f := fun i => (y - (y + I3.toFun.gy x y)) i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    have := Finset.sum_nonneg (s := Finset.univ)
      (f := fun i => (x - proj (K1 I3.c1 I3.ν y) (x - I3.toFun.gx x y)) i ^ 2)
      (fun i _ => sq_nonneg _)
    simp only at *
    linarith
  have e : (y - (y + I3.toFun.gy x y)) 0 = -1 := by
    show y 0 - (y 0 + C0.toFun.gy x y 0) = -1; rw [C0_gy]; ring
  rw [e] at hge
  norm_num [I3] at hres
  norm_num at hge
  linarith

end CoupledMinMaxHardness.MSB2I


open CoupledMinMaxHardness CoupledMinMaxHardness.MSB2I in
theorem solution :
    (∃ I : QVIInst, I.Promised ∧ I.ν = 0 ∧ ¬ ∃ z : Fin I.d → ℝ, I.toFun.IsSol I.ε 0 z) ∧
    (∃ I : LMMInst, I.Base ∧ I.ν = 0 ∧ I.toMMCore.Indep ∧
      ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y) ∧
    (∃ I : GDAInst, I.Base ∧ I.ν = 0 ∧ I.toMMCore.Indep ∧
      ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y) ∧
    (∀ (d n : ℕ) (P : QVIFun d n) (L : ℝ), P.KakutaniPromise L → ∃ z, P.IsFixed 0 z) ∧
    (∃ I : KakInst, I.Promised ∧ I.ν = 0 ∧ (∃ z, I.toFun.IsFixed 0 z) ∧
      ∀ z, I.toFun.IsFixed 0 z → ∃ i, z i ∉ Set.range ((↑) : ℚ → ℝ)) :=
  ⟨⟨I1, I1_promised, rfl, I1_nosol⟩, ⟨I2, I2_base, rfl, C0_indep, I2_nosol⟩,
    ⟨I3, I3_base, rfl, C0_indep, I3_nosol⟩,
    fun _ _ P L h => MSB2K.kakutani_Q P L h, ⟨I5, I5_promised, rfl, I5_exists, I5_irrational⟩⟩
