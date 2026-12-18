-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.realSymmetric_cyclic_bound256
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T23:27:11.299199+00:00
-- url     : https://prove2.me/submissions/c0c33fff-05d9-47a4-a52e-9fc6297b4d49
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5b.hex_15.Thm_HlawkaSchatten_SchattenSharpness_schatten_column_support
import Theorems.hex_29.hex_28.Thm_HlawkaSchatten_SchattenSharpness_hilbert_sum_cyclic_bound
import Theorems.hex_c5.hex_c5.Thm_HlawkaSchatten_SchattenSharpness_incompatible_column_centers256
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Symmetric

set_option autoImplicit false
set_option maxHeartbeats 1200000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.SchattenSharpness

/-! A direct lower bound from the cyclic ratio at t = 1. -/

namespace HlawkaSchatten.SchattenSharpness

open HlawkaSchatten.DiagonalConstruction

private theorem ratio_den_pos {p : ℝ} (hp : 1 < p) {t : ℝ}
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) : 0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp₀ := zero_lt_one.trans hp
  have tp : 0 ≤ t ^ p := Real.rpow_nonneg (by linarith only [ht.1]) _
  have pw : (2:ℝ) < 2 ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (show (1:ℝ) < 2 by norm_num) hp
  have abs1 : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have sm : |1-t| ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) abs1 hp₀.le
  have cmp : 2 * |1-t| ^ p + 2 ^ p < 2 ^ p * (t ^ p + 2) := by
    linarith only [pw,sm,mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) tp]
  have bd := Real.rpow_lt_rpow (by positivity) cmp (one_div_pos.mpr hp₀)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_one_div_cancel hp₀.ne', Real.rpow_one] at bd
  unfold cyclicA cyclicB
  linarith only [bd]

private theorem ratio_mem_bound {p : ℝ} (hp : 1 < p) : cyclicRatio p 1 ≤ cyclicConstant p := by
  have hp₀ := zero_lt_one.trans hp
  have hi := one_div_pos.mpr hp₀
  have ca : Continuous (cyclicA p) :=
    ((continuous_id.rpow_const (fun _ => Or.inr hp₀.le)).add continuous_const).rpow_const
      (fun _ => Or.inr hi.le)
  have cb : Continuous (cyclicB p) :=
    ((continuous_const.mul ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ => Or.inr hp₀.le))).add continuous_const).rpow_const (fun _ => Or.inr hi.le)
  have cont : ContinuousOn (cyclicRatio p) (Set.Icc (1/2:ℝ) 2) := by
    unfold cyclicRatio
    exact ((continuous_const.mul ca).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn.div
      ((continuous_const.mul ca).sub (continuous_const.mul cb)).continuousOn
      (fun _ ht => (ratio_den_pos hp ht).ne')
  exact le_csSup (isCompact_Icc.image_of_continuousOn cont).bddAbove
    (Set.mem_image_of_mem _ (by norm_num : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 2))

theorem cyclic_lower_256 (p : ℝ) (hp : 256 ≤ p) :
    76 ≤ HlawkaSchatten.DiagonalConstruction.cyclicConstant p := by
  have hp₁ : 1 < p := by linarith
  have hp₀ := zero_lt_one.trans hp₁
  have small : (3:ℝ) ^ (1/p) ≤ 228/227 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) hp₀]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
    rw [show (256:ℝ) = ((256:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ha : cyclicA p 1 = (3:ℝ) ^ (1/p) := by norm_num [cyclicA]
  have hb : cyclicB p 1 = 2 := by
    unfold cyclicB
    rw [sub_self, abs_zero, Real.zero_rpow hp₀.ne', mul_zero, zero_add,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div_cancel hp₀.ne', Real.rpow_one]
  refine le_trans ?_ (ratio_mem_bound hp₁)
  unfold cyclicRatio
  apply (le_div_iff₀ (ratio_den_pos hp₁ (by norm_num : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 2))).mpr
  rw [ha,hb,show |(2:ℝ)-1|=1 by norm_num]
  linarith only [small]

end HlawkaSchatten.SchattenSharpness

/-! An explicit common center when the three dual pair deficits have sufficient sum. -/

namespace HlawkaSchatten.SchattenSharpness

private theorem deficit_side {K a b d x y z n : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hs : 0 < a+b+d) (large : 2 ≤ (K-1)*(a+b+d))
    (hx : |x| ≤ n) (hy : |y| ≤ n) (hz : |z| ≤ n)
    (pair : x+y ≤ (2-d)*n) :
    K*(x+y) - (a+b+d)⁻¹ * (a*x+b*y+d*z) ≤ (2*K-1)*n := by
  have hn := (abs_nonneg _).trans hx
  have hpos : 0 ≤ (K-1)*(a+b+d) := by linarith only [large]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sub, mul_inv_cancel_left₀ hs.ne']
  linarith only [mul_le_mul_of_nonneg_left pair hpos,
    mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (add_nonneg hb hd),
    mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (add_nonneg ha hd),
    mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hd,
    mul_le_mul_of_nonneg_right large (mul_nonneg hd hn)]

/-- Weight each form by the deficit of the opposite pair. The test set can be
arbitrary and no norm laws are needed for its size function. -/
theorem common_center_of_deficits {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : E → Prop) (N : E → ℝ) (f g h : E →ₗ[ℝ] ℝ)
    (hf : ∀ X, P X → |f X| ≤ N X) (hg : ∀ X, P X → |g X| ≤ N X)
    (hh : ∀ X, P X → |h X| ≤ N X)
    (K : ℝ) (hK : 1 < K) (dfg dfh dgh : ℝ)
    (dfg0 : 0 ≤ dfg) (dfh0 : 0 ≤ dfh) (dgh0 : 0 ≤ dgh)
    (hfg : ∀ X, P X → f X + g X ≤ (2-dfg)*N X)
    (hfh : ∀ X, P X → f X + h X ≤ (2-dfh)*N X)
    (hgh : ∀ X, P X → g X + h X ≤ (2-dgh)*N X)
    (large : 2 ≤ (K-1)*(dfg+dfh+dgh)) :
    ∃ u : E →ₗ[ℝ] ℝ, (∀ X, P X → u X ≤ N X) ∧
      (∀ X, P X → K*(f X+g X)-u X ≤ (2*K-1)*N X) ∧
      (∀ X, P X → K*(f X+h X)-u X ≤ (2*K-1)*N X) ∧
      (∀ X, P X → K*(g X+h X)-u X ≤ (2*K-1)*N X) := by
  have pos : 0 < dfg+dfh+dgh := by
    by_contra! small
    linarith only [large, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hK.le) small]
  let u : E →ₗ[ℝ] ℝ := (dfg+dfh+dgh)⁻¹ • (dgh • f + dfh • g + dfg • h)
  have formula (X : E) :
      u X = (dfg+dfh+dgh)⁻¹ * (dgh*f X + dfh*g X + dfg*h X) := rfl
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [formula]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_inv_cancel_left₀ pos.ne']
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hf X hX)).2 dgh0,
      mul_le_mul_of_nonneg_left (abs_le.mp (hg X hX)).2 dfh0,
      mul_le_mul_of_nonneg_left (abs_le.mp (hh X hX)).2 dfg0]
  · intro X hX
    have eq : dgh+dfh+dfg = dfg+dfh+dgh := by ac_rfl
    rw [formula]
    simpa only [eq] using deficit_side dgh0 dfh0 dfg0 (eq.symm ▸ pos) (eq.symm ▸ large)
      (hf X hX) (hg X hX) (hh X hX) (hfg X hX)
  · intro X hX
    have eq : dgh+dfg+dfh = dfg+dfh+dgh := by ac_rfl
    rw [formula]
    simpa only [add_comm,add_assoc,add_left_comm] using
      deficit_side dgh0 dfg0 dfh0 (eq.symm ▸ pos) (eq.symm ▸ large)
        (hf X hX) (hh X hX) (hg X hX) (hfh X hX)
  · intro X hX
    have eq : dfh+dfg+dgh = dfg+dfh+dgh := by ac_rfl
    rw [formula]
    simpa only [add_comm,add_assoc,add_left_comm] using
      deficit_side dfh0 dfg0 dgh0 (eq.symm ▸ pos) (eq.symm ▸ large)
        (hg X hX) (hh X hX) (hf X hX) (hgh X hX)

end HlawkaSchatten.SchattenSharpness

/-! A common center for three linear forms dominated by a real seminorm. -/

namespace HlawkaSchatten.SchattenSharpness

/-- Apply algebraic Hahn–Banach on the graph of addition. The fourth coordinate
of the extension is the center and the other three are the residuals. -/
theorem common_center {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Seminorm ℝ E) (f g h : E →ₗ[ℝ] ℝ)
    (hf : ∀ X, f X ≤ M X) (hg : ∀ X, g X ≤ M X) (hh : ∀ X, h X ≤ M X)
    (K : ℝ) (hK : 1 ≤ K)
    (bound : ∀ A B C, M A + M B + M C - M (A+B+C) ≤
      K * ((M A+M B-M (A+B)) + (M A+M C-M (A+C)) + (M B+M C-M (B+C)))) :
    ∃ u : E →ₗ[ℝ] ℝ, (∀ X, u X ≤ M X) ∧
      (∀ X, K*(f X + g X)-u X ≤ (2*K-1)*M X) ∧
      (∀ X, K*(f X + h X)-u X ≤ (2*K-1)*M X) ∧
      (∀ X, K*(g X + h X)-u X ≤ (2*K-1)*M X) := by
  let s : E × E × E →ₗ[ℝ] E :=
    { toFun := fun x => x.1 + x.2.1 + x.2.2
      map_add' := by intro x y; simp; abel
      map_smul' := by intro r x; simp [smul_add] }
  let F : E × E × E →ₗ[ℝ] ℝ := K • (f+g).coprod ((f+h).coprod (g+h))
  let φ : ((E × E × E) × E) →ₗ.[ℝ] ℝ :=
    ⟨s.graph, F.comp ((LinearMap.fst ℝ (E × E × E) E).comp s.graph.subtype)⟩
  let N : (E × E × E) × E → ℝ := fun x =>
    (2*K-1)*(M x.1.1 + M x.1.2.1 + M x.1.2.2) + M x.2
  have hom (r : ℝ) (hr : 0 < r) (x) : N (r • x) = r * N x := by
    simp only [N, Prod.smul_fst, Prod.smul_snd, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos hr]
    ring
  have subadd (x y) : N (x+y) ≤ N x + N y := by
    have h₁ := add_le_add (add_le_add (map_add_le_add M x.1.1 y.1.1)
      (map_add_le_add M x.1.2.1 y.1.2.1)) (map_add_le_add M x.1.2.2 y.1.2.2)
    simp only [N, Prod.fst_add, Prod.snd_add]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*K-1 by linarith only [hK]),
      map_add_le_add M x.2 y.2]
  have dom : ∀ x : φ.domain, φ x ≤ N x := by
    rintro ⟨⟨⟨A,B,C⟩,D⟩,hD⟩
    change D = A+B+C at hD
    subst D
    change K*((f A+g A)+((f B+h B)+(g C+h C))) ≤
      (2*K-1)*(M A+M B+M C) + M (A+B+C)
    have pairs := add_le_add (add_le_add (hf (A+B)) (hg (A+C))) (hh (B+C))
    simp only [map_add] at pairs
    linarith only [mul_le_mul_of_nonneg_left pairs (zero_le_one.trans hK), bound A B C]
  obtain ⟨G, agrees, major⟩ := exists_extension_of_le_sublinear φ N hom subadd dom
  let u : E →ₗ[ℝ] ℝ := G.comp (LinearMap.inr ℝ (E × E × E) E)
  have center (X : E) : u X ≤ M X := by
    change G (0,X) ≤ M X
    simpa [N] using major (0,X)
  have residual (A B C : E) :
      K*((f A+g A)+((f B+h B)+(g C+h C))) - u (A+B+C) ≤
        (2*K-1)*(M A + M B + M C) := by
    have same := agrees ⟨((A,B,C),A+B+C),rfl⟩
    change G ((A,B,C),A+B+C) = K*((f A+g A)+((f B+h B)+(g C+h C))) at same
    have cap := major ((A,B,C),0)
    change G ((A,B,C),0) ≤ (2*K-1)*(M A+M B+M C) + M 0 at cap
    rw [map_zero,add_zero] at cap
    have add : G ((A,B,C),0) + u (A+B+C) = G ((A,B,C),A+B+C) := by
      change G ((A,B,C),0) + G (0,A+B+C) = _
      rw [← map_add]
      simp
    linarith only [same,cap,add]
  refine ⟨u,center,?_,?_,?_⟩
  · intro X; simpa using residual X 0 0
  · intro X; simpa using residual 0 X 0
  · intro X; simpa using residual 0 0 X

end HlawkaSchatten.SchattenSharpness

private theorem simultaneous_forms (p : ℝ) (hp : 2 ≤ p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (f g h : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ)
    (joint : ∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           g X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           h X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p)) (hk : 1 ≤ cyclicConstant p) :
    ∃ u : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ,
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → u X ≤ schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+g X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(g X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let h1 : Fact (1 ≤ q) := ⟨by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let L : (H →ₗ[ℝ] H) →ₗ[ℝ] PiLp q (fun _ : Fin (Module.finrank ℝ H) => H) :=
    (WithLp.linearEquiv q ℝ (Fin (Module.finrank ℝ H) → H)).symm.toLinearMap.comp
      (LinearMap.pi (fun i => LinearMap.applyₗ (R := ℝ) (M₂ := H) (b i)))
  have normL (X : H →ₗ[ℝ] H) : ‖L X‖ = (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (show 0 < q.toReal by rwa [hq]), hq]
    rfl
  let M := (normSeminorm ℝ (PiLp q (fun _ : Fin (Module.finrank ℝ H) => H))).comp L
  have ev (X) : M X = (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) := normL X
  have dom (X) : M X ≤ schattenPNorm p X := (ev X).trans_le ((schatten_column_support p hp H).1 b X)
  have bound (A B C : H →ₗ[ℝ] H) : M A + M B + M C - M (A+B+C) ≤
      cyclicConstant p * ((M A+M B-M (A+B)) + (M A+M C-M (A+C)) + (M B+M C-M (B+C))) := by
    have key := hilbert_sum_cyclic_bound p hp (Module.finrank ℝ H) H
      (fun i => A (b i)) (fun i => B (b i)) (fun i => C (b i))
    simp only [ev]
    exact key
  obtain ⟨u,hu,uv,uw,vw⟩ := common_center M f g h
    (fun X => (joint X).1.trans_eq (ev X).symm)
    (fun X => (joint X).2.1.trans_eq (ev X).symm)
    (fun X => (joint X).2.2.trans_eq (ev X).symm) _ hk bound
  have cap (X) := mul_le_mul_of_nonneg_left (dom X)
      (show 0 ≤ 2*cyclicConstant p-1 by linarith)
  exact ⟨u,fun X _ => (hu X).trans (dom X),fun X _ => (uv X).trans (cap X),
    fun X _ => (uw X).trans (cap X), fun X _ => (vw X).trans (cap X)⟩

theorem solution
    (p : ℝ) (hp : 256 ≤ p)
    (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A B C : H →ₗ[ℝ] H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hC : C.IsSymmetric) :
    tripleGap (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) A B C ≤
      cyclicConstant p * pairGapSum (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) A B C := by
  have hp2 : 2 ≤ p := by linarith
  have hlarge := cyclic_lower_256 p hp
  have hk : 1 < cyclicConstant p := by linarith
  obtain ⟨col,rep⟩ := schatten_column_support p hp2 H
  obtain ⟨bf, f, hf, ef⟩ := rep (A+B)
  obtain ⟨bg, g, hg, eg⟩ := rep (A+C)
  obtain ⟨bh, h, hh, eh⟩ := rep (B+C)
  have two_sided (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
      (l : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ)
      (hl : ∀ X, l X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p))
      (X : H →ₗ[ℝ] H) : |l X| ≤ schattenPNorm p X := by
    apply le_trans _ (col b X)
    refine abs_le.mpr ⟨neg_le.mp ?_, hl X⟩
    simpa only [map_neg,LinearMap.neg_apply,norm_neg] using hl (-X)
  have result : ∃ u : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ,
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → u X ≤ schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+g X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(g X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) := by
    by_cases j : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           g X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           h X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p)
    · obtain ⟨b,jb⟩ := j
      exact simultaneous_forms p hp2 b f g h jb hk.le
    by_cases small : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → f X + g X ≤ (2-a)*schattenPNorm p X) →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → f X + h X ≤ (2-b)*schattenPNorm p X) →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → g X + h X ≤ (2-c)*schattenPNorm p X) →
      (cyclicConstant p - 1) * (a+b+c) < 2
    · exact incompatible_column_centers256 p hp H f g h ⟨bf,hf⟩ ⟨bg,hg⟩ ⟨bh,hh⟩ j small
    · push Not at small
      obtain ⟨a,b,c,ha,hb,hc,hfg,hfh,hgh,big⟩ := small
      exact common_center_of_deficits (fun X : H →ₗ[ℝ] H => X.IsSymmetric)
        (schattenPNorm p) f g h (fun X _ => two_sided bf f hf X)
        (fun X _ => two_sided bg g hg X) (fun X _ => two_sided bh h hh X)
        _ hk a b c ha hb hc hfg hfh hgh big
  obtain ⟨u,hu,lA,lB,lC⟩ := result
  have ht := hu _ ((hA.add hB).add hC)
  rw [map_add, map_add] at ht
  rw [map_add] at ef eg eh
  unfold tripleGap pairGapSum pairGap
  rw [← ef, ← eg, ← eh]
  linarith only [ht,lA A hA,lB B hB,lC C hC]
