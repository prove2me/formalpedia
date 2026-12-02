-- Prove2me | solution 1 for ChanceStateCtrl.General.theorem_2_2_subdiff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:42:57.285278+00:00
-- url     : https://prove2.me/submissions/200c0619-f059-42d6-ab7f-49f4fa156540

import Mathlib
import Definitions.hex_7d.hex_f6.Def_ChanceStateCtrl_General_Setting
import Definitions.hex_87.hex_e8.Def_ChanceStateCtrl_General_Radial
import Theorems.hex_e8.hex_0b.Thm_ChanceStateCtrl_General_theorem_2_2_lipschitz
import Theorems.hex_09.hex_02.Thm_ChanceStateCtrl_General_eq_14_spherical_radial

open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The difference quotient of `f` in direction `h`. -/
noncomputable def dq (f : U → ℝ) (h : U) (x : U × ℝ) : ℝ := (f (x.1 + x.2 • h) - f x.1) / x.2

/-- The filter `u' → ū, t ↓ 0`. -/
abbrev FF (ub : U) : Filter (U × ℝ) := 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)

lemma clarkeDir_eq (f : U → ℝ) (ub h : U) : clarkeDir f ub h = limsup (dq f h) (FF ub) := rfl

lemma tendsto_base (ub h : U) : Tendsto (fun x : U × ℝ => x.1 + x.2 • h) (FF ub) (𝓝 ub) := by
  have hcont : Continuous (fun q : U × ℝ => q.1 + q.2 • h) := by fun_prop
  have := hcont.tendsto (ub, 0)
  simp only [zero_smul, add_zero] at this
  refine this.mono_left ?_
  rw [nhds_prod_eq]
  exact Filter.prod_mono le_rfl nhdsWithin_le_nhds

lemma tendsto_shift (ub h : U) :
    Tendsto (fun x : U × ℝ => (x.1 + x.2 • h, x.2)) (FF ub) (FF ub) :=
  (tendsto_base ub h).prodMk tendsto_snd

lemma tendsto_scale (ub : U) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : U × ℝ => (x.1, r * x.2)) (FF ub) (FF ub) := by
  refine tendsto_fst.prodMk ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun t : ℝ => r * t) (𝓝[>] (0 : ℝ)) (𝓝 (r * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.comp tendsto_snd
  · have : ∀ᶠ x : U × ℝ in FF ub, 0 < x.2 :=
      tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
    filter_upwards [this] with x hx
    exact mul_pos hr hx

lemma ev_ball (ub h : U) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in FF ub, x.1 ∈ Metric.ball ub r ∧ x.1 + x.2 • h ∈ Metric.ball ub r ∧ 0 < x.2 := by
  have h1 : ∀ᶠ x : U × ℝ in FF ub, x.1 ∈ Metric.ball ub r :=
    tendsto_fst.eventually (Metric.ball_mem_nhds ub hr)
  have h2 : ∀ᶠ x : U × ℝ in FF ub, x.1 + x.2 • h ∈ Metric.ball ub r :=
    (tendsto_base ub h).eventually (Metric.ball_mem_nhds ub hr)
  have h3 : ∀ᶠ x : U × ℝ in FF ub, 0 < x.2 :=
    tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
  filter_upwards [h1, h2, h3] with x a b c using ⟨a, b, c⟩

variable {f : U → ℝ} {ub : U} {K : NNReal} {r0 : ℝ}

lemma dq_abs_le (hL : LipschitzOnWith K f (Metric.ball ub r0)) (h : U) (x : U × ℝ)
    (h1 : x.1 ∈ Metric.ball ub r0) (h2 : x.1 + x.2 • h ∈ Metric.ball ub r0) (h3 : 0 < x.2) :
    |dq f h x| ≤ K * ‖h‖ := by
  have := hL.dist_le_mul _ h2 _ h1
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg h3.le] at this
  rw [dq, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  linarith

lemma dq_bound (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) :
    ∀ᶠ x in FF ub, |dq f h x| ≤ K * ‖h‖ := by
  filter_upwards [ev_ball ub h hr0] with x ⟨a, b, c⟩ using dq_abs_le hL h x a b c

lemma isBdd (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) :
    (FF ub).IsBoundedUnder (· ≤ ·) (dq f h) :=
  isBoundedUnder_of_eventually_le (a := K * ‖h‖)
    (by filter_upwards [dq_bound hL hr0 h] with x hx using le_of_abs_le hx)

lemma isCobdd (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) :
    (FF ub).IsCoboundedUnder (· ≤ ·) (dq f h) :=
  isCoboundedUnder_le_of_eventually_le (FF ub) (x := -(K * ‖h‖))
    (by filter_upwards [dq_bound hL hr0 h] with x hx using neg_le_of_abs_le hx)

lemma cd_le (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) (M : ℝ)
    (hM : ∀ᶠ x in FF ub, dq f h x ≤ M) : clarkeDir f ub h ≤ M :=
  limsup_le_of_le (isCobdd hL hr0 h) hM

lemma ev_le (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in FF ub, dq f h x ≤ clarkeDir f ub h + ε := by
  have := eventually_lt_of_limsup_lt (f := FF ub) (u := dq f h)
    (b := clarkeDir f ub h + ε) (by rw [clarkeDir_eq]; linarith) (isBdd hL hr0 h)
  filter_upwards [this] with x hx using hx.le

lemma le_cd (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) (M : ℝ)
    (hM : ∃ᶠ x in FF ub, M ≤ dq f h x) : M ≤ clarkeDir f ub h :=
  le_limsup_of_frequently_le hM (isBdd hL hr0 h)

lemma cd_abs (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) :
    |clarkeDir f ub h| ≤ K * ‖h‖ := by
  rw [abs_le]
  constructor
  · apply le_cd hL hr0
    exact (by filter_upwards [dq_bound hL hr0 h] with x hx using neg_le_of_abs_le hx :
      ∀ᶠ x in FF ub, -(K * ‖h‖) ≤ dq f h x).frequently
  · apply cd_le hL hr0
    filter_upwards [dq_bound hL hr0 h] with x hx using le_of_abs_le hx

lemma cd_zero : clarkeDir f ub 0 = 0 := by
  have : dq f 0 = fun _ => 0 := by funext x; simp [dq]
  rw [clarkeDir_eq, this, limsup_const]

lemma cd_add (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h k : U) :
    clarkeDir f ub (h + k) ≤ clarkeDir f ub h + clarkeDir f ub k := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e1 := ev_le hL hr0 h (half_pos hε)
  have e2 := (tendsto_shift ub h).eventually (ev_le hL hr0 k (half_pos hε))
  have e3 : ∀ᶠ x in FF ub, 0 < x.2 :=
    tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
  apply cd_le hL hr0
  filter_upwards [e1, e2, e3] with x hx1 hx2 hx3
  have : dq f (h + k) x = dq f k (x.1 + x.2 • h, x.2) + dq f h x := by
    simp only [dq, smul_add, add_assoc]
    field_simp
    ring
  rw [this]
  linarith

lemma cd_smul_le (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) {r : ℝ}
    (hr : 0 < r) : clarkeDir f ub (r • h) ≤ r * clarkeDir f ub h := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e2 := (tendsto_scale ub hr).eventually (ev_le hL hr0 h (div_pos hε hr))
  have e3 : ∀ᶠ x in FF ub, 0 < x.2 :=
    tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
  apply cd_le hL hr0
  filter_upwards [e2, e3] with x hx2 hx3
  have : dq f (r • h) x = r * dq f h (x.1, r * x.2) := by
    simp only [dq, smul_smul]
    rw [mul_comm x.2 r]
    field_simp
  rw [this]
  calc r * dq f h (x.1, r * x.2) ≤ r * (clarkeDir f ub h + ε / r) :=
        mul_le_mul_of_nonneg_left hx2 hr.le
    _ = r * clarkeDir f ub h + ε := by field_simp

lemma cd_smul (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h : U) {r : ℝ}
    (hr : 0 < r) : clarkeDir f ub (r • h) = r * clarkeDir f ub h := by
  apply le_antisymm (cd_smul_le hL hr0 h hr)
  have := cd_smul_le hL hr0 (r • h) (inv_pos.2 hr)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left this hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2

lemma cd_sub_le (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) (h k : U) :
    clarkeDir f ub h - clarkeDir f ub k ≤ K * ‖h - k‖ := by
  have := cd_add hL hr0 k (h - k)
  rw [add_sub_cancel] at this
  have h2 := le_of_abs_le (cd_abs hL hr0 (h - k))
  linarith

lemma cd_lipschitz (hL : LipschitzOnWith K f (Metric.ball ub r0)) (hr0 : 0 < r0) :
    LipschitzWith K (clarkeDir f ub) := by
  refine LipschitzWith.of_dist_le_mul fun h k => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have a := cd_sub_le hL hr0 h k
  have b := cd_sub_le hL hr0 k h
  rw [norm_sub_rev] at b
  constructor <;> linarith

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

/-- radii of the shrinking boxes -/
noncomputable def rho (r0 : ℝ) (h : U) (n : ℕ) : ℝ := r0 / ((n + 1) * (1 + ‖h‖))

/-- shrinking boxes -/
def Bx (ub : U) (r0 : ℝ) (h : U) (n : ℕ) : Set (U × ℝ) :=
  Metric.ball ub (rho r0 h n) ×ˢ Ioo 0 (rho r0 h n)

lemma rho_pos {r0 : ℝ} (hr0 : 0 < r0) (h : U) (n : ℕ) : 0 < rho r0 h n := by
  unfold rho; positivity

lemma Bx_mem {ub : U} {r0 : ℝ} (hr0 : 0 < r0) (h : U) (n : ℕ) : Bx ub r0 h n ∈ FF ub :=
  prod_mem_prod (Metric.ball_mem_nhds _ (rho_pos hr0 h n)) (Ioo_mem_nhdsGT (rho_pos hr0 h n))

lemma Bx_open (ub : U) (r0 : ℝ) (h : U) (n : ℕ) : IsOpen (Bx ub r0 h n) :=
  Metric.isOpen_ball.prod isOpen_Ioo

lemma Bx_props {ub : U} {r0 : ℝ} (hr0 : 0 < r0) (h : U) (n : ℕ) (x : U × ℝ)
    (hx : x ∈ Bx ub r0 h n) :
    x.1 ∈ Metric.ball ub r0 ∧ x.1 + x.2 • h ∈ Metric.ball ub r0 ∧ 0 < x.2 := by
  obtain ⟨h1, h2a, h2b⟩ := hx
  rw [Metric.mem_ball] at h1 ⊢
  have hnh : 0 ≤ ‖h‖ := norm_nonneg h
  have hr : rho r0 h n * (1 + ‖h‖) ≤ r0 := by
    unfold rho
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n + 1 := by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ r0 * (1 + ‖h‖))]
  refine ⟨?_, ?_, h2a⟩
  · nlinarith
  · rw [Metric.mem_ball]
    calc dist (x.1 + x.2 • h) ub ≤ dist x.1 ub + ‖x.2 • h‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
      _ = dist x.1 ub + x.2 * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg h2a.le]
      _ < rho r0 h n + rho r0 h n * ‖h‖ := by
          have := mul_le_mul_of_nonneg_right h2b.le hnh
          linarith
      _ = rho r0 h n * (1 + ‖h‖) := by ring
      _ ≤ r0 := hr

lemma rho_small {r0 : ℝ} (hr0 : 0 < r0) (h : U) {a : ℝ} (ha : 0 < a) : ∃ n, rho r0 h n < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r0 / a)
  refine ⟨n, ?_⟩
  unfold rho
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ ha] at hn
  have : (1 : ℝ) ≤ 1 + ‖h‖ := by have := norm_nonneg h; linarith
  nlinarith

variable {K : NNReal} {r0 : ℝ} {ub : U}

lemma dq_contAt {g : U → ℝ} (hL : LipschitzOnWith K g (Metric.ball ub r0)) (h : U) (x : U × ℝ)
    (h1 : x.1 ∈ Metric.ball ub r0) (h2 : x.1 + x.2 • h ∈ Metric.ball ub r0) (h3 : 0 < x.2) :
    ContinuousAt (dq g h) x := by
  have hc1 : ContinuousAt g (x.1 + x.2 • h) :=
    hL.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h2)
  have hc2 : ContinuousAt g x.1 := hL.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h1)
  have hm : ContinuousAt (fun y : U × ℝ => y.1 + y.2 • h) x := by fun_prop
  show ContinuousAt (fun y : U × ℝ => (g (y.1 + y.2 • h) - g y.1) / y.2) x
  exact ((ContinuousAt.comp (f := fun y : U × ℝ => y.1 + y.2 • h) hc1 hm).sub
    (ContinuousAt.comp (f := Prod.fst) hc2 continuousAt_fst)).div continuousAt_snd h3.ne'

/-- The countable approximating sup. -/
noncomputable def Ssup (Dd : Set (U × ℝ)) (f : U → V → ℝ) (ub : U) (r0 : ℝ) (h : U) (n : ℕ)
    (v : V) : ℝ :=
  ⨆ x : ↥(Dd ∩ Bx ub r0 h n), dq (fun u => f u v) h x

section
variable {Dd : Set (U × ℝ)} (hDd : Dense Dd) {f : U → V → ℝ}
  (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0)
include hDd hL hr0

lemma inter_nonempty (h : U) (n : ℕ) : Nonempty ↥(Dd ∩ Bx ub r0 h n) := by
  obtain ⟨y, hy⟩ := hDd.inter_open_nonempty (Bx ub r0 h n) (Bx_open ub r0 h n)
    ⟨(ub, rho r0 h n / 2), Metric.mem_ball_self (rho_pos hr0 h n),
      half_pos (rho_pos hr0 h n), half_lt_self (rho_pos hr0 h n)⟩
  exact ⟨⟨y, hy.2, hy.1⟩⟩

lemma Ssup_bdd (h : U) (n : ℕ) (v : V) :
    BddAbove (range fun x : ↥(Dd ∩ Bx ub r0 h n) => dq (fun u => f u v) h x) := by
  refine ⟨K * ‖h‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, b, c⟩ := Bx_props hr0 h n x.1 x.2.2
  exact le_of_abs_le (dq_abs_le (hL v) h x a b c)

lemma Ssup_abs (h : U) (n : ℕ) (v : V) : |Ssup Dd f ub r0 h n v| ≤ K * ‖h‖ := by
  have := inter_nonempty hDd hL hr0 h n
  rw [abs_le]
  constructor
  · obtain ⟨x⟩ := inter_nonempty hDd hL hr0 h n
    obtain ⟨a, b, c⟩ := Bx_props hr0 h n x.1 x.2.2
    exact (neg_le_of_abs_le (dq_abs_le (hL v) h x a b c)).trans
      (le_ciSup (Ssup_bdd hDd hL hr0 h n v) x)
  · refine ciSup_le fun x => ?_
    obtain ⟨a, b, c⟩ := Bx_props hr0 h n x.1 x.2.2
    exact le_of_abs_le (dq_abs_le (hL v) h x a b c)

lemma dq_le_Ssup (h : U) (n : ℕ) (v : V) (x : U × ℝ) (hx : x ∈ Bx ub r0 h n) :
    dq (fun u => f u v) h x ≤ Ssup Dd f ub r0 h n v := by
  have hcl : x ∈ closure (Bx ub r0 h n ∩ Dd) := hDd.open_subset_closure_inter (Bx_open ub r0 h n) hx
  obtain ⟨a, b, c⟩ := Bx_props hr0 h n x hx
  refine ContinuousWithinAt.closure_le hcl
    (dq_contAt (hL v) h x a b c).continuousWithinAt continuousWithinAt_const ?_
  intro y hy
  exact le_ciSup (Ssup_bdd hDd hL hr0 h n v) ⟨y, hy.2, hy.1⟩

lemma cd_eq_iInf (h : U) (v : V) :
    clarkeDir (fun u => f u v) ub h = ⨅ n, Ssup Dd f ub r0 h n v := by
  have hbdd : BddBelow (range fun n => Ssup Dd f ub r0 h n v) :=
    ⟨-(K * ‖h‖), by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (Ssup_abs hDd hL hr0 h n v)⟩
  apply le_antisymm
  · exact le_ciInf fun n => cd_le (hL v) hr0 h _
      (Filter.mem_of_superset (Bx_mem hr0 h n) fun x hx => dq_le_Ssup hDd hL hr0 h n v x hx)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := ev_le (hL v) hr0 h hε
    obtain ⟨t1, ht1, t2, ht2, hsub⟩ := Filter.mem_prod_iff.1 hev
    obtain ⟨a, ha, hab⟩ := Metric.mem_nhds_iff.1 ht1
    obtain ⟨b, hb, hbb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ht2
    obtain ⟨n, hn⟩ := rho_small hr0 h (lt_min ha hb)
    have := inter_nonempty hDd hL hr0 h n
    refine (ciInf_le hbdd n).trans (ciSup_le fun x => ?_)
    obtain ⟨-, hx1, hx2a, hx2b⟩ := x.2
    have : (x : U × ℝ) ∈ t1 ×ˢ t2 := by
      refine ⟨hab ?_, hbb ⟨hx2a, ?_⟩⟩
      · exact Metric.ball_subset_ball (le_of_lt (lt_of_lt_of_le hn (min_le_left _ _))) hx1
      · exact lt_trans hx2b (lt_of_lt_of_le hn (min_le_right _ _))
    exact hsub this

lemma Ssup_antitone (h : U) (v : V) : Antitone fun n => Ssup Dd f ub r0 h n v := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := inter_nonempty hDd hL hr0 h (n + 1)
  refine ciSup_le fun x => dq_le_Ssup hDd hL hr0 h n v x ?_
  obtain ⟨-, hx1, hx2a, hx2b⟩ := x.2
  have hle : rho r0 h (n + 1) ≤ rho r0 h n := by
    unfold rho
    apply div_le_div_of_nonneg_left hr0.le (by positivity)
    push_cast
    nlinarith [norm_nonneg h]
  exact ⟨Metric.ball_subset_ball hle hx1, hx2a, lt_of_lt_of_le hx2b hle⟩

lemma tendsto_Ssup (h : U) (v : V) :
    Tendsto (fun n => Ssup Dd f ub r0 h n v) atTop (𝓝 (clarkeDir (fun u => f u v) ub h)) := by
  rw [cd_eq_iInf hDd hL hr0 h v]
  exact tendsto_atTop_ciInf (Ssup_antitone hDd hL hr0 h v)
    ⟨-(K * ‖h‖), by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (Ssup_abs hDd hL hr0 h n v)⟩

lemma Ssup_meas (hDc : Dd.Countable) (hmeas : ∀ u, Measurable (f u)) (h : U) (n : ℕ) :
    Measurable (Ssup Dd f ub r0 h n) := by
  haveI : Countable ↥(Dd ∩ Bx ub r0 h n) := (hDc.mono inter_subset_left).to_subtype
  unfold Ssup
  refine Measurable.iSup fun x => ?_
  unfold dq
  exact ((hmeas _).sub (hmeas _)).div_const _

lemma cd_meas (hDc : Dd.Countable) (hmeas : ∀ u, Measurable (f u)) (h : U) :
    Measurable fun v => clarkeDir (fun u => f u v) ub h := by
  have : (fun v => clarkeDir (fun u => f u v) ub h) = fun v => ⨅ n, Ssup Dd f ub r0 h n v := by
    funext v; exact cd_eq_iInf hDd hL hr0 h v
  rw [this]
  exact Measurable.iInf fun n => Ssup_meas hDd hL hr0 hDc hmeas h n

end

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

/-- Carathéodory functions compose with a.e.-strongly measurable maps. -/
lemma carath [TopologicalSpace.SeparableSpace U] {μ : Measure V} (c : V → U → ℝ)
    (hc : ∀ h, Measurable fun v => c v h) (hcont : ∀ v, Continuous (c v)) (w : V → U)
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun v => c v (w v)) μ := by
  letI : MeasurableSpace U := borel U
  haveI : BorelSpace U := ⟨rfl⟩
  have hG : Measurable (Function.uncurry fun (h : U) (v : V) => c v h) :=
    measurable_uncurry_of_continuous_of_measurable (fun v => hcont v) hc
  have hpair : AEMeasurable (fun v => (w v, v)) μ := hw.aemeasurable.prodMk aemeasurable_id
  exact (hG.comp_aemeasurable hpair).aestronglyMeasurable

/-- The submodule of Bochner integrable maps `V → U`. -/
def Esub (μ : Measure V) : Submodule ℝ (V → U) where
  carrier := {w | Integrable w μ}
  add_mem' := fun ha hb => Integrable.add ha hb
  zero_mem' := integrable_zero V U μ
  smul_mem' := fun c _ hw => Integrable.smul c hw

section main
variable [TopologicalSpace.SeparableSpace U] {μ : Measure V} [IsFiniteMeasure μ]
  {K : NNReal} {r0 : ℝ} {ub : U} {f : U → V → ℝ}
  (hmeas : ∀ u, Measurable (f u)) (hint : ∀ u, Integrable (f u) μ)
  (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0)
include hmeas hint hL hr0

lemma Phi_lip : LipschitzOnWith (K * Real.toNNReal (μ.real univ))
    (fun u => ∫ v, f u v ∂μ) (Metric.ball ub r0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, ← integral_sub (hint x) (hint y)]
  calc |∫ v, (f x v - f y v) ∂μ| = ‖∫ v, (f x v - f y v) ∂μ‖ := rfl
    _ ≤ ∫ v, ‖f x v - f y v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _v, (K * dist x y : ℝ) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun v => ?_)
        have := (hL v).dist_le_mul x hx y hy
        rwa [Real.dist_eq] at this
    _ = _ := by
        rw [integral_const, smul_eq_mul]
        push_cast
        rw [Real.coe_toNNReal _ measureReal_nonneg]
        ring

/-- Reverse Fatou step: `Φ°(ū; h) ≤ ∫ c(v, h) dμ`. -/
lemma cd_integral_le (h : U) :
    clarkeDir (fun u => ∫ v, f u v ∂μ) ub h ≤ ∫ v, clarkeDir (fun u => f u v) ub h ∂μ := by
  obtain ⟨Dd, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (U × ℝ)
  have hSm := Ssup_meas hDd hL hr0 hDc hmeas h
  have hbound : ∀ n v, |Ssup Dd f ub r0 h n v| ≤ K * ‖h‖ := Ssup_abs hDd hL hr0 h
  have hSint : ∀ n, Integrable (Ssup Dd f ub r0 h n) μ := fun n =>
    Integrable.mono' (integrable_const (K * ‖h‖)) (hSm n).aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hbound n v)
  have hle : ∀ n, clarkeDir (fun u => ∫ v, f u v ∂μ) ub h ≤ ∫ v, Ssup Dd f ub r0 h n v ∂μ := by
    intro n
    apply cd_le (Phi_lip (μ := μ) hmeas hint hL hr0) hr0 h
    refine Filter.mem_of_superset (Bx_mem hr0 h n) fun x hx => ?_
    show dq (fun u => ∫ v, f u v ∂μ) h x ≤ _
    have : dq (fun u => ∫ v, f u v ∂μ) h x = ∫ v, dq (fun u => f u v) h x ∂μ := by
      unfold dq
      rw [← integral_sub (hint _) (hint _), integral_div]
    rw [this]
    refine integral_mono ?_ (hSint n) fun v => dq_le_Ssup hDd hL hr0 h n v x hx
    unfold dq
    exact ((hint _).sub (hint _)).div_const _
  have htend := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => K * ‖h‖)
    (fun n => (hSm n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hbound n v)
    (Eventually.of_forall fun v => tendsto_Ssup hDd hL hr0 h v)
  exact ge_of_tendsto' htend hle

lemma cdv_meas (h : U) : Measurable fun v => clarkeDir (fun u => f u v) ub h := by
  obtain ⟨Dd, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (U × ℝ)
  exact cd_meas hDd hL hr0 hDc hmeas h

lemma cdv_int (w : V → U) (hw : Integrable w μ) :
    Integrable (fun v => clarkeDir (fun u => f u v) ub (w v)) μ := by
  refine Integrable.mono' (hw.norm.const_mul K) ?_ (Eventually.of_forall fun v => ?_)
  · exact carath _ (cdv_meas hmeas hint hL hr0) (fun v => (cd_lipschitz (hL v) hr0).continuous)
      w hw.aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact cd_abs (hL v) hr0 (w v)

/-- The sublinear functional `N(w) = ∫ c(v, w(v)) dμ` on integrable maps. -/
noncomputable def Nf (μ : Measure V) (f : U → V → ℝ) (ub : U) (w : Esub (U := U) μ) : ℝ :=
  ∫ v, clarkeDir (fun u => f u v) ub (w.1 v) ∂μ

lemma Nf_add (w1 w2 : Esub (U := U) μ) : Nf μ f ub (w1 + w2) ≤ Nf μ f ub w1 + Nf μ f ub w2 := by
  unfold Nf
  rw [← integral_add (cdv_int hmeas hint hL hr0 _ w1.2) (cdv_int hmeas hint hL hr0 _ w2.2)]
  refine integral_mono (cdv_int hmeas hint hL hr0 _ (w1 + w2).2)
    ((cdv_int hmeas hint hL hr0 _ w1.2).add (cdv_int hmeas hint hL hr0 _ w2.2)) fun v => ?_
  exact cd_add (hL v) hr0 _ _

lemma Nf_smul (r : ℝ) (hr : 0 < r) (w : Esub (U := U) μ) : Nf μ f ub (r • w) = r * Nf μ f ub w := by
  unfold Nf
  rw [← integral_const_mul]
  congr 1
  funext v
  exact cd_smul (hL v) hr0 (w.1 v) hr

lemma Nf_le (w : Esub (U := U) μ) : Nf μ f ub w ≤ K * ∫ v, ‖w.1 v‖ ∂μ := by
  unfold Nf
  rw [← integral_const_mul]
  refine integral_mono (cdv_int hmeas hint hL hr0 _ w.2) (w.2.norm.const_mul _) fun v => ?_
  exact le_of_abs_le (cd_abs (hL v) hr0 _)

lemma Nf_ae_zero (w : Esub (U := U) μ) (hw : w.1 =ᵐ[μ] 0) : Nf μ f ub w = 0 := by
  unfold Nf
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with v hv
  simp only [Pi.zero_apply] at hv ⊢
  rw [hv]; exact cd_zero

end main

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

/-- constant maps -/
def constE (μ : Measure V) [IsFiniteMeasure μ] : U →ₗ[ℝ] Esub (U := U) μ where
  toFun h := ⟨fun _ => h, integrable_const h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma constE_inj [Nonempty V] (μ : Measure V) [IsFiniteMeasure μ] : Function.Injective (constE (U := U) μ) := by
  intro a b hab
  obtain ⟨v⟩ := ‹Nonempty V›
  have := congrArg (fun w : Esub (U := U) μ => w.1 v) hab
  simpa [constE] using this

/-- `F(v) • h` for `F ∈ L²`. -/
noncomputable def sm {μ : Measure V} [IsFiniteMeasure μ] (F : Lp ℝ 2 μ) (h : U) : Esub (U := U) μ :=
  ⟨fun v => (F : V → ℝ) v • h, ((Lp.memLp F).integrable one_le_two).smul_const h⟩

section hb
variable [TopologicalSpace.SeparableSpace U] {μ : Measure V} [IsFiniteMeasure μ] [Nonempty V]
  {K : NNReal} {r0 : ℝ} {ub : U} {f : U → V → ℝ}
  (hmeas : ∀ u, Measurable (f u)) (hint : ∀ u, Integrable (f u) μ)
  (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0)
include hmeas hint hL hr0

lemma exists_G (ζ : StrongDual ℝ U)
    (hζ : ∀ h, ζ h ≤ clarkeDir (fun u => ∫ v, f u v ∂μ) ub h) :
    ∃ G : Esub (U := U) μ →ₗ[ℝ] ℝ, (∀ h, G (constE μ h) = ζ h) ∧ ∀ w, G w ≤ Nf μ f ub w := by
  set e := LinearEquiv.ofInjective (constE (U := U) μ) (constE_inj μ) with he
  let fp : Esub (U := U) μ →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range (constE (U := U) μ), (ζ : U →ₗ[ℝ] ℝ) ∘ₗ e.symm.toLinearMap⟩
  have hmem : ∀ h, e h = ⟨constE μ h, LinearMap.mem_range_self _ h⟩ := fun h =>
    Subtype.ext (LinearEquiv.ofInjective_apply _ h)
  obtain ⟨G, hG1, hG2⟩ := exists_extension_of_le_sublinear fp (Nf μ f ub)
    (fun c hc x => Nf_smul hmeas hint hL hr0 c hc x) (Nf_add hmeas hint hL hr0) (by
      intro x
      obtain ⟨h, hh⟩ := e.surjective x
      subst hh
      show ζ (e.symm (e h)) ≤ Nf μ f ub ((e h : LinearMap.range (constE (U := U) μ)) : Esub μ)
      rw [LinearEquiv.symm_apply_apply, hmem h]
      exact (hζ h).trans (cd_integral_le hmeas hint hL hr0 h))
  refine ⟨G, fun h => ?_, hG2⟩
  have := hG1 (e h)
  rw [hmem h] at this
  rw [this]
  show ζ (e.symm _) = ζ h
  rw [← hmem h, LinearEquiv.symm_apply_apply]

variable {G : Esub (U := U) μ →ₗ[ℝ] ℝ} (hG : ∀ w, G w ≤ Nf μ f ub w)
include hG

lemma G_ae (w : Esub (U := U) μ) (hw : w.1 =ᵐ[μ] 0) : G w = 0 := by
  have h1 : G w ≤ 0 := (hG w).trans (Nf_ae_zero hmeas hint hL hr0 w hw).le
  have h2 : G (-w) ≤ 0 := (hG (-w)).trans (Nf_ae_zero hmeas hint hL hr0 (-w) (by
    filter_upwards [hw] with v hv
    show -(w.1 v) = 0
    rw [show w.1 v = 0 from hv, neg_zero])).le
  rw [map_neg] at h2
  linarith

lemma G_congr (w1 w2 : Esub (U := U) μ) (hw : w1.1 =ᵐ[μ] w2.1) : G w1 = G w2 := by
  have := G_ae hmeas hint hL hr0 hG (w1 - w2) (by
    filter_upwards [hw] with v hv
    show w1.1 v - w2.1 v = 0
    rw [hv, sub_self])
  rw [map_sub] at this
  linarith

lemma G_abs (w : Esub (U := U) μ) : |G w| ≤ K * ∫ v, ‖w.1 v‖ ∂μ := by
  rw [abs_le]
  constructor
  · have := (hG (-w)).trans (Nf_le hmeas hint hL hr0 (-w))
    rw [map_neg] at this
    have e : ∫ v, ‖(-w).1 v‖ ∂μ = ∫ v, ‖w.1 v‖ ∂μ := by
      congr 1; funext v; exact norm_neg _
    rw [e] at this
    linarith
  · exact (hG w).trans (Nf_le hmeas hint hL hr0 w)

lemma int_abs_le (F : Lp ℝ 2 μ) :
    ∫ v, |(F : V → ℝ) v| ∂μ ≤
      ‖indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)‖ * ‖F‖ := by
  have e1 : ∫ v, |(F : V → ℝ) v| ∂μ = ∫ v, ((|F| : Lp ℝ 2 μ) : V → ℝ) v ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs F] with v hv
    rw [hv]
  have e2 := L2.inner_indicatorConstLp_one (μ := μ) MeasurableSet.univ (measure_ne_top μ univ)
    (abs F)
  rw [Measure.restrict_univ] at e2
  rw [e1, ← e2]
  calc _ ≤ abs (inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ))
        (abs F)) := le_abs_self _
    _ ≤ _ := by
        have := abs_real_inner_le_norm (indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top μ univ) (1 : ℝ)) |F|
        rwa [norm_abs_eq_norm] at this

end hb

/-- the functional `F ↦ G(F • h)` on `L²` -/
noncomputable def LamL [TopologicalSpace.SeparableSpace U] {μ : Measure V} [IsFiniteMeasure μ]
    [Nonempty V] {K : NNReal} {r0 : ℝ} {ub : U} {f : U → V → ℝ}
    (hmeas : ∀ u, Measurable (f u)) (hint : ∀ u, Integrable (f u) μ)
    (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0)
    (G : Esub (U := U) μ →ₗ[ℝ] ℝ) (hG : ∀ w, G w ≤ Nf μ f ub w) (h : U) :
    Lp ℝ 2 μ →ₗ[ℝ] ℝ where
  toFun F := G (sm F h)
  map_add' F1 F2 := by
    rw [← map_add]
    apply G_congr hmeas hint hL hr0 hG
    filter_upwards [Lp.coeFn_add F1 F2] with v hv
    show (F1 + F2 : Lp ℝ 2 μ) v • h = (F1 : V → ℝ) v • h + (F2 : V → ℝ) v • h
    rw [hv, Pi.add_apply, add_smul]
  map_smul' r F := by
    rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
    apply G_congr hmeas hint hL hr0 hG
    filter_upwards [Lp.coeFn_smul r F] with v hv
    show (r • F : Lp ℝ 2 μ) v • h = r • ((F : V → ℝ) v • h)
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_smul]

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

section hb2
variable [TopologicalSpace.SeparableSpace U] {μ : Measure V} [IsFiniteMeasure μ] [Nonempty V]
  {K : NNReal} {r0 : ℝ} {ub : U} {f : U → V → ℝ}
  (hmeas : ∀ u, Measurable (f u)) (hint : ∀ u, Integrable (f u) μ)
  (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0)
include hmeas hint hL hr0

lemma exists_a {G : Esub (U := U) μ →ₗ[ℝ] ℝ} (hG : ∀ w, G w ≤ Nf μ f ub w) :
    ∃ a : U →ₗ[ℝ] Lp ℝ 2 μ, ∀ h F, inner ℝ (a h) F = G (sm F h) := by
  set C1 := ‖indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)‖
  have bound : ∀ h F, ‖LamL hmeas hint hL hr0 G hG h F‖ ≤ (K * ‖h‖ * C1) * ‖F‖ := by
    intro h F
    show |G (sm F h)| ≤ _
    refine (G_abs hmeas hint hL hr0 hG (sm F h)).trans ?_
    have e : ∫ v, ‖(sm F h).1 v‖ ∂μ = (∫ v, |(F : V → ℝ) v| ∂μ) * ‖h‖ := by
      rw [← integral_mul_const]
      congr 1; funext v
      show ‖(F : V → ℝ) v • h‖ = _
      rw [norm_smul, Real.norm_eq_abs]
    rw [e]
    have := int_abs_le hmeas hint hL hr0 hG F
    have hK : (0 : ℝ) ≤ K := K.2
    calc (K : ℝ) * ((∫ v, |(F : V → ℝ) v| ∂μ) * ‖h‖) ≤ K * ((C1 * ‖F‖) * ‖h‖) := by
          gcongr
      _ = _ := by ring
  let Lam : U → (Lp ℝ 2 μ →L[ℝ] ℝ) := fun h =>
    (LamL hmeas hint hL hr0 G hG h).mkContinuous _ (bound h)
  have Lam_apply : ∀ h F, Lam h F = G (sm F h) := fun h F => rfl
  have Lam_add : ∀ h k, Lam (h + k) = Lam h + Lam k := by
    intro h k; ext F
    rw [ContinuousLinearMap.add_apply, Lam_apply, Lam_apply, Lam_apply, ← map_add]
    congr 1; apply Subtype.ext; funext v
    show (F : V → ℝ) v • (h + k) = (F : V → ℝ) v • h + (F : V → ℝ) v • k
    rw [smul_add]
  have Lam_smul : ∀ (r : ℝ) h, Lam (r • h) = r • Lam h := by
    intro r h; ext F
    rw [ContinuousLinearMap.smul_apply, Lam_apply, Lam_apply, ← map_smul]
    congr 1; apply Subtype.ext; funext v
    show (F : V → ℝ) v • (r • h) = r • ((F : V → ℝ) v • h)
    rw [smul_comm]
  refine ⟨{ toFun := fun h => (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (Lam h),
            map_add' := fun h k => by simp only [Lam_add, map_add]
            map_smul' := fun r h => by
              simp only [Lam_smul, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply]
              rfl }, fun h F => ?_⟩
  show inner ℝ ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (Lam h)) F = G (sm F h)
  rw [InnerProductSpace.toDual_symm_apply]
  exact Lam_apply h F

lemma exists_density (ζ : StrongDual ℝ U)
    (hζ : ∀ h, ζ h ≤ clarkeDir (fun u => ∫ v, f u v ∂μ) ub h) :
    ∃ a : U →ₗ[ℝ] Lp ℝ 2 μ,
      (∀ h, (a h : V → ℝ) ≤ᵐ[μ] fun v => clarkeDir (fun u => f u v) ub h) ∧
      ∀ h, ∫ v, (a h : V → ℝ) v ∂μ = ζ h := by
  obtain ⟨G, hG1, hG2⟩ := exists_G hmeas hint hL hr0 ζ hζ
  obtain ⟨a, ha⟩ := exists_a hmeas hint hL hr0 hG2
  have hK1 : ∀ h (A : Set V) (hA : MeasurableSet A), ∫ x in A, (a h : V → ℝ) x ∂μ =
      G ⟨A.indicator (fun _ => h), (integrable_const h).indicator hA⟩ := by
    intro h A hA
    rw [← L2.inner_indicatorConstLp_one hA (measure_ne_top μ A), real_inner_comm, ha]
    apply G_congr hmeas hint hL hr0 hG2
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top μ A)
      (c := (1 : ℝ))] with v hv
    show (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) : V → ℝ) v • h = A.indicator _ v
    rw [hv]
    by_cases hvA : v ∈ A
    · simp [hvA]
    · simp [hvA]
  refine ⟨a, fun h => ?_, fun h => ?_⟩
  · refine ae_le_of_forall_setIntegral_le ((Lp.memLp (a h)).integrable one_le_two)
      (cdv_int hmeas hint hL hr0 (fun _ => h) (integrable_const h)) fun A hA _ => ?_
    rw [hK1 h A hA]
    refine (hG2 _).trans (le_of_eq ?_)
    unfold Nf
    rw [← integral_indicator hA]
    congr 1; funext v
    by_cases hvA : v ∈ A
    · simp [hvA]
    · simp only [hvA, not_false_eq_true, indicator_of_notMem]
      exact cd_zero
  · have := hK1 h univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this, ← hG1 h]
    congr 1
    apply Subtype.ext
    funext v
    simp [constE]

end hb2

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

/-- rational combinations of a sequence -/
noncomputable def emb (D : ℕ → U) (l : List (ℚ × ℕ)) : U := (l.map fun p => (p.1 : ℝ) • D p.2).sum

lemma emb_append (D : ℕ → U) (l1 l2 : List (ℚ × ℕ)) : emb D (l1 ++ l2) = emb D l1 + emb D l2 := by
  simp [emb]

lemma emb_smul (D : ℕ → U) (q : ℚ) (l : List (ℚ × ℕ)) :
    emb D (l.map fun p => (q * p.1, p.2)) = (q : ℝ) • emb D l := by
  induction l with
  | nil => simp [emb]
  | cons p l ih =>
    simp only [emb, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, Rat.cast_mul, mul_smul]

lemma emb_single (D : ℕ → U) (n : ℕ) : emb D [((1 : ℚ), n)] = D n := by simp [emb]

/-- Pointwise lifting: a ℚ-linear, `K`-dominated functional on the rational span of a dense
sequence extends to a continuous linear functional dominated by `c`. -/
lemma pointwise_lift {D : ℕ → U} (hD : DenseRange D) {K : NNReal} (c : U → ℝ)
    (hc : LipschitzWith K c) (hcb : ∀ h, |c h| ≤ K * ‖h‖) (t : U → ℝ)
    (hadd : ∀ l1 l2, t (emb D l1 + emb D l2) = t (emb D l1) + t (emb D l2))
    (hsm : ∀ (q : ℚ) l, t ((q : ℝ) • emb D l) = q * t (emb D l))
    (hle : ∀ l, t (emb D l) ≤ c (emb D l)) :
    ∃ L : StrongDual ℝ U, (∀ l, L (emb D l) = t (emb D l)) ∧ (∀ h, L h ≤ c h) ∧
      ∀ h, |L h| ≤ K * ‖h‖ := by
  set H0 := range (emb D) with hH0
  have hdense : Dense H0 := hD.mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, emb_single D n⟩)
  have hneg : ∀ l, t (emb D l) ≤ K * ‖emb D l‖ := fun l => (hle l).trans (le_of_abs_le (hcb _))
  have hsub : ∀ l1 l2, t (emb D l1) - t (emb D l2) ≤ K * ‖emb D l1 - emb D l2‖ := by
    intro l1 l2
    have e1 : emb D l1 - emb D l2 = emb D (l1 ++ l2.map fun p => ((-1 : ℚ) * p.1, p.2)) := by
      rw [emb_append, emb_smul]; push_cast; simp [sub_eq_add_neg]
    have e2 := hadd l1 (l2.map fun p => ((-1 : ℚ) * p.1, p.2))
    rw [emb_smul, hsm] at e2
    have e3 := hneg (l1 ++ l2.map fun p => ((-1 : ℚ) * p.1, p.2))
    rw [← e1] at e3
    have e4 : emb D l1 + (((-1 : ℚ)) : ℝ) • emb D l2 = emb D l1 - emb D l2 := by
      push_cast; simp [sub_eq_add_neg]
    rw [e4] at e2
    push_cast at e2
    linarith
  have hlip : LipschitzOnWith K t H0 := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨l1, rfl⟩ _ ⟨l2, rfl⟩
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have a1 := hsub l1 l2
    have a2 := hsub l2 l1
    rw [norm_sub_rev] at a2
    constructor <;> linarith
  obtain ⟨g, hg, hgt⟩ := hlip.extend_real
  have hgc : Continuous g := hg.continuous
  -- additivity
  have gadd : ∀ x y, g (x + y) = g x + g y := by
    have hcl : IsClosed {p : U × U | g (p.1 + p.2) = g p.1 + g p.2} :=
      isClosed_eq (hgc.comp (continuous_fst.add continuous_snd))
        ((hgc.comp continuous_fst).add (hgc.comp continuous_snd))
    have hsub' : H0 ×ˢ H0 ⊆ {p : U × U | g (p.1 + p.2) = g p.1 + g p.2} := by
      rintro ⟨_, _⟩ ⟨⟨l1, rfl⟩, ⟨l2, rfl⟩⟩
      show g (emb D l1 + emb D l2) = g (emb D l1) + g (emb D l2)
      rw [← emb_append, ← hgt ⟨_, rfl⟩, ← hgt ⟨_, rfl⟩, ← hgt ⟨_, rfl⟩, emb_append, hadd]
    intro x y
    have := (hcl.closure_subset_iff.2 hsub') (by rw [(hdense.prod hdense).closure_eq]; trivial :
      (x, y) ∈ closure (H0 ×ˢ H0))
    exact this
  have gsmul : ∀ (r : ℝ) x, g (r • x) = r * g x := by
    have hcl : IsClosed {p : ℝ × U | g (p.1 • p.2) = p.1 * g p.2} :=
      isClosed_eq (hgc.comp (continuous_fst.smul continuous_snd))
        (continuous_fst.mul (hgc.comp continuous_snd))
    have hsub' : (range ((↑) : ℚ → ℝ)) ×ˢ H0 ⊆ {p : ℝ × U | g (p.1 • p.2) = p.1 * g p.2} := by
      rintro ⟨_, _⟩ ⟨⟨q, rfl⟩, ⟨l, rfl⟩⟩
      show g ((q : ℝ) • emb D l) = q * g (emb D l)
      rw [← emb_smul, ← hgt ⟨_, rfl⟩, ← hgt ⟨_, rfl⟩, emb_smul, hsm]
    intro r x
    have hd : Dense ((range ((↑) : ℚ → ℝ)) ×ˢ H0) := (Rat.denseRange_cast (𝕜 := ℝ)).prod hdense
    exact (hcl.closure_subset_iff.2 hsub') (show (r, x) ∈ closure _ by rw [hd.closure_eq]; trivial)
  have g0 : g 0 = 0 := by have := gadd 0 0; simp at this; linarith
  have gbd : ∀ h, |g h| ≤ K * ‖h‖ := by
    intro h
    have := hg.dist_le_mul h 0
    rwa [Real.dist_eq, g0, sub_zero, dist_zero_right] at this
  let Lm : U →ₗ[ℝ] ℝ := { toFun := g, map_add' := gadd, map_smul' := gsmul }
  refine ⟨Lm.mkContinuous K (fun h => by rw [Real.norm_eq_abs]; exact gbd h), fun l => ?_, ?_,
    fun h => gbd h⟩
  · exact (hgt ⟨l, rfl⟩).symm
  · have hcl : IsClosed {h | g h ≤ c h} := isClosed_le hgc hc.continuous
    have hsub' : H0 ⊆ {h | g h ≤ c h} := by
      rintro _ ⟨l, rfl⟩
      show g (emb D l) ≤ c (emb D l)
      rw [← hgt ⟨l, rfl⟩]; exact hle l
    intro h
    exact (hcl.closure_subset_iff.2 hsub') (by rw [hdense.closure_eq]; trivial)

end CSCThm22Aux


open MeasureTheory Filter Topology Set
open ChanceStateCtrl.General

namespace CSCThm22Aux

set_option linter.unusedSectionVars false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V]

/-- Clarke (1983), Theorem 2.7.2 (scalar-selection form): for integrands that are uniformly
Lipschitz near `ū` on a separable space, `∂^C (∫ f(·, v) dμ)(ū) ⊆ ∫ ∂^C_u f(ū, v) dμ`. -/
theorem clarke_integral [TopologicalSpace.SeparableSpace U] {μ : Measure V} [IsFiniteMeasure μ]
    [Nonempty V] {K : NNReal} {r0 : ℝ} {ub : U} {f : U → V → ℝ}
    (hmeas : ∀ u, Measurable (f u)) (hint : ∀ u, Integrable (f u) μ)
    (hL : ∀ v, LipschitzOnWith K (fun u => f u v) (Metric.ball ub r0)) (hr0 : 0 < r0) :
    clarkeSubdiff (fun u => ∫ v, f u v ∂μ) ub ⊆
      aumann μ (fun v => clarkeSubdiff (fun u => f u v) ub) := by
  intro ζ hζ
  obtain ⟨a, hale, haint⟩ := exists_density hmeas hint hL hr0 ζ hζ
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq U
  set c : V → U → ℝ := fun v h => clarkeDir (fun u => f u v) ub h with hcdef
  set T : U → V → ℝ := fun h v => (a h : V → ℝ) v with hT
  set P : V → Prop := fun v =>
    (∀ l1 l2, T (emb D l1 + emb D l2) v = T (emb D l1) v + T (emb D l2) v) ∧
    (∀ (q : ℚ) l, T ((q : ℝ) • emb D l) v = q * T (emb D l) v) ∧
    (∀ l, T (emb D l) v ≤ c v (emb D l)) with hP
  have hgood : ∀ᵐ v ∂μ, P v := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro l1; rw [ae_all_iff]; intro l2
      have := Lp.coeFn_add (a (emb D l1)) (a (emb D l2))
      rw [← map_add] at this
      filter_upwards [this] with v hv
      simp only [hT, hv, Pi.add_apply]
    · rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro l
      have := Lp.coeFn_smul (q : ℝ) (a (emb D l))
      rw [← map_smul] at this
      filter_upwards [this] with v hv
      simp only [hT, hv, Pi.smul_apply, smul_eq_mul]
    · rw [ae_all_iff]; intro l
      exact hale (emb D l)
  have hex : ∀ v, ∃ L : StrongDual ℝ U, (P v → (∀ l, L (emb D l) = T (emb D l) v) ∧
      (∀ h, L h ≤ c v h)) ∧ ∀ h, |L h| ≤ K * ‖h‖ := by
    intro v
    by_cases hv : P v
    · obtain ⟨L, h1, h2, h3⟩ := pointwise_lift hD (c v) (cd_lipschitz (hL v) hr0)
        (fun h => cd_abs (hL v) hr0 h) (fun h => T h v) hv.1 hv.2.1 hv.2.2
      exact ⟨L, fun _ => ⟨h1, h2⟩, h3⟩
    · exact ⟨0, fun h => absurd h hv, fun h => by simp; positivity⟩
  choose s hs1 hs2 using hex
  have hsae : ∀ l, (fun v => s v (emb D l)) =ᵐ[μ] (a (emb D l) : V → ℝ) := by
    intro l
    filter_upwards [hgood] with v hv
    exact ((hs1 v) hv).1 l
  have hdense : Dense (range (emb D)) :=
    hD.mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, emb_single D n⟩)
  have hsm : ∀ h, AEStronglyMeasurable (fun v => s v h) μ := by
    intro h
    obtain ⟨x, hx, hxh⟩ := mem_closure_iff_seq_limit.1 (hdense.closure_eq ▸ mem_univ h :
      h ∈ closure (range (emb D)))
    choose l hl using hx
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n v => s v (emb D (l n)))
      (fun n => (Lp.aestronglyMeasurable (a (emb D (l n)))).congr (hsae (l n)).symm)
      (Eventually.of_forall fun v => ?_)
    have : Tendsto (fun n => emb D (l n)) atTop (𝓝 h) := by
      simp only [hl]; exact hxh
    exact ((s v).continuous.tendsto h).comp this
  have hsint : ∀ h, Integrable (fun v => s v h) μ := fun h =>
    Integrable.mono' (integrable_const (K * ‖h‖)) (hsm h)
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hs2 v h)
  have hI : ∀ h, ∫ v, s v h ∂μ = ζ h := by
    have hlipI : LipschitzWith (K * Real.toNNReal (μ.real univ)) (fun h => ∫ v, s v h ∂μ) := by
      refine LipschitzWith.of_dist_le_mul fun h k => ?_
      rw [Real.dist_eq, ← integral_sub (hsint h) (hsint k)]
      have e : (fun v => s v h - s v k) = fun v => s v (h - k) := by
        funext v; rw [map_sub]
      rw [e]
      calc |∫ v, s v (h - k) ∂μ| = ‖∫ v, s v (h - k) ∂μ‖ := rfl
        _ ≤ ∫ v, ‖s v (h - k)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _v, (K * ‖h - k‖ : ℝ) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun v => ?_)
            show ‖s v (h - k)‖ ≤ K * ‖h - k‖
            rw [Real.norm_eq_abs]; exact hs2 v _
        _ = _ := by
            rw [integral_const, smul_eq_mul, dist_eq_norm]
            push_cast
            rw [Real.coe_toNNReal _ measureReal_nonneg]
            ring
    have hcl : IsClosed {h | ∫ v, s v h ∂μ = ζ h} :=
      isClosed_eq hlipI.continuous ζ.continuous
    have hsub : range (emb D) ⊆ {h | ∫ v, s v h ∂μ = ζ h} := by
      rintro _ ⟨l, rfl⟩
      show ∫ v, s v (emb D l) ∂μ = ζ (emb D l)
      rw [integral_congr_ae (hsae l)]
      exact haint _
    intro h
    exact (hcl.closure_subset_iff.2 hsub) (show h ∈ closure _ by rw [hdense.closure_eq]; trivial)
  refine ⟨s, ?_, hsint, fun h => (hI h).symm⟩
  filter_upwards [hgood] with v hv
  exact ((hs1 v) hv).2

/-- The Clarke subdifferential of a function Lipschitz near `ū` is nonempty. -/
lemma clarke_nonempty {g : U → ℝ} {ub : U} {K : NNReal} {r0 : ℝ}
    (hL : LipschitzOnWith K g (Metric.ball ub r0)) (hr0 : 0 < r0) :
    (clarkeSubdiff g ub).Nonempty := by
  let fp : U →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  obtain ⟨G, -, hG⟩ := exists_extension_of_le_sublinear fp (clarkeDir g ub)
    (fun c hc x => cd_smul hL hr0 x hc) (cd_add hL hr0) (by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_bot] at hx
      subst hx
      show (0 : ↥(⊥ : Submodule ℝ U) →ₗ[ℝ] ℝ) _ ≤ _
      rw [LinearMap.zero_apply, cd_zero])
  have hb : ∀ h, |G h| ≤ K * ‖h‖ := by
    intro h
    rw [abs_le]
    constructor
    · have := (hG (-h)).trans (le_of_abs_le (cd_abs hL hr0 (-h)))
      rw [map_neg, norm_neg] at this
      linarith
    · exact (hG h).trans (le_of_abs_le (cd_abs hL hr0 h))
  exact ⟨G.mkContinuous K (fun h => by rw [Real.norm_eq_abs]; exact hb h), fun h => hG h⟩

end CSCThm22Aux


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped MatrixOrder Pointwise
open ChanceStateCtrl.General

theorem solution {Ω U : Type*} [MeasurableSpace Ω] [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin m)) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (g : U → EuclideanSpace ℝ (Fin m) → ℝ) (hA : Assumption21 P ξ Sigma g)
    (ub : U) (h10 : g ub 0 < 0)
    (h12 : ModerateGrowth g Sigma ub ∨ Bornology.IsBounded {z | g ub z ≤ 0}) :
    clarkeSubdiff (probFn P ξ g) ub ⊆
        aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub) ∧
      (sphereLaw m {v | ¬ (clarkeSubdiff (fun u => radialProb Sigma g u v) ub).Subsingleton} = 0 →
        (∃ x, clarkeSubdiff (probFn P ξ g) ub = {x}) ∧
          clarkeSubdiff (probFn P ξ g) ub =
            aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub)) := by
  classical
  haveI := hA.isProb
  haveI := hA.separable
  have hm := hA.dim_pos
  have hσ0 : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere Set.univ ≠ 0 := by
    intro h
    have := (Measure.toSphere_eq_zero_iff_finrank
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))).1 (Measure.measure_univ_eq_zero.1 h)
    rw [finrank_euclideanSpace_fin] at this
    exact hm.ne' this
  haveI : IsFiniteMeasure (sphereLaw m) := ⟨by
    rw [sphereLaw, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hσ0 (measure_ne_top _ _)]
    exact ENNReal.one_lt_top⟩
  haveI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩⟩
  have hgu : ∀ u, Continuous (g u) := fun u =>
    hA.locLip.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hmeasE : ∀ u, Measurable fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      chiLaw m {r : ℝ | 0 ≤ r ∧ g u (r • sqrtCov Sigma (v : EuclideanSpace ℝ (Fin m))) ≤ 0} := by
    intro u
    set S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) :=
      {q | 0 ≤ q.2 ∧ g u (q.2 • sqrtCov Sigma (q.1 : EuclideanSpace ℝ (Fin m))) ≤ 0} with hSdef
    have hS : MeasurableSet S := by
      apply IsClosed.measurableSet
      apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
      exact isClosed_le ((hgu u).comp (continuous_snd.smul
        ((sqrtCov Sigma).continuous.comp (continuous_subtype_val.comp continuous_fst))))
        continuous_const
    haveI : SFinite (chiLaw m) := by unfold chiLaw; infer_instance
    exact measurable_measure_prodMk_left (ν := chiLaw m) (s := S) hS
  have hmeas : ∀ u, Measurable (fun v => radialProb Sigma g u v) := fun u => (hmeasE u).ennreal_toReal
  have hfin : chiLaw m univ ≠ ⊤ := by
    have hint0 : IntegrableOn (fun r : ℝ => r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun x : ℝ => x ^ ((m - 1 : ℕ) : ℝ) * Real.exp (-(1 / 2) * x ^ 2))
          (Set.Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by
          have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      refine IntegrableOn.congr_fun h1 (fun x hx => ?_) measurableSet_Ioi
      rw [Real.rpow_natCast]
      congr 2; ring
    have hInt : Integrable (chiDensity m) := by
      have e : chiDensity m =
          (Set.Ici 0).indicator (fun t => chiConst m * (t ^ (m - 1) * Real.exp (-t ^ 2 / 2))) := by
        funext t
        unfold chiDensity
        by_cases ht : 0 ≤ t
        · rw [if_pos ht, indicator_of_mem (mem_Ici.2 ht), mul_assoc]
        · rw [if_neg ht, indicator_of_notMem (fun h => ht (mem_Ici.1 h))]
      rw [e, integrable_indicator_iff measurableSet_Ici]
      exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hint0).const_mul _
    rw [chiLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hInt.lintegral_lt_top).ne
  have hint : ∀ u, Integrable (fun v => radialProb Sigma g u v) (sphereLaw m) := fun u =>
    Integrable.mono' (integrable_const (chiLaw m univ).toReal) (hmeas u).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        show ‖(chiLaw m _).toReal‖ ≤ _
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hfin (measure_mono (subset_univ _)))
  obtain ⟨⟨K, t, ht, hK⟩, -⟩ := theorem_2_2_lipschitz P ξ Sigma g hA ub h10 h12
  obtain ⟨r0, hr0, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hL : ∀ v, LipschitzOnWith K (fun u => radialProb Sigma g u v) (Metric.ball ub r0) := fun v =>
    (hK v).mono hball
  have hphi : probFn P ξ g = fun u => ∫ v, radialProb Sigma g u v ∂(sphereLaw m) :=
    funext (eq_14_spherical_radial P ξ Sigma g hA)
  have hsub := CSCThm22Aux.clarke_integral (μ := sphereLaw m) hmeas hint hL hr0
  rw [hphi]
  refine ⟨hsub, fun hnull => ?_⟩
  have hss : ∀ᵐ v ∂(sphereLaw m), (clarkeSubdiff (fun u => radialProb Sigma g u v) ub).Subsingleton :=
    ae_iff.2 hnull
  have huniq : ∀ x ∈ aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub),
      ∀ y ∈ aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub), x = y := by
    rintro x ⟨s1, hs1, -, hx⟩ y ⟨s2, hs2, -, hy⟩
    have hae : ∀ᵐ v ∂(sphereLaw m), s1 v = s2 v := by
      filter_upwards [hs1, hs2, hss] with v a b c using c a b
    ext h
    rw [hx h, hy h]
    exact integral_congr_ae (by filter_upwards [hae] with v hv; rw [hv])
  obtain ⟨x0, hx0⟩ := CSCThm22Aux.clarke_nonempty (CSCThm22Aux.Phi_lip (μ := sphereLaw m) hmeas hint hL hr0) hr0
  have hx0A := hsub hx0
  refine ⟨⟨x0, ?_⟩, ?_⟩
  · ext y
    constructor
    · intro hy; exact huniq y (hsub hy) x0 hx0A
    · rintro rfl; exact hx0
  · ext y
    constructor
    · exact fun hy => hsub hy
    · intro hy; rw [huniq y hy x0 hx0A]; exact hx0

