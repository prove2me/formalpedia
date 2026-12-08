-- Prove2me | solution 1 for FiniteEnergyPlane.exists_clm_boundedContinuous_rep_diskW2p
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T16:52:40.688377+00:00
-- url     : https://prove2.me/submissions/3ed494d3-183b-4e63-98d2-62df184cdc5d

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Theorems.hex_f2.hex_1e.Thm_FiniteEnergyPlane_exists_norm_le_sobolevNorm_closedBall
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions



/-!
# D-N child U: the continuous representative of `W^{2,4}_T` jets

A continuous linear map `U : diskW2p e c₀ →L C_b(ℂ, V 1 × L(ℂ, V 1))` with `U x = (x.1, x.2.1)`
almost everywhere on the unit disk.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

noncomputable section

namespace DNU

abbrev L1 := ℂ [×1]→L[ℝ] V 1

instance : IsFiniteMeasure diskMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-! ### The radial retraction onto the closed disk -/

def rt (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

lemma continuous_rt : Continuous rt := by
  have h : Continuous (fun z : ℂ => (max 1 ‖z‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀ fun z => by positivity
  exact h.smul continuous_id

lemma rt_mem (z : ℂ) : rt z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, rt, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < max 1 ‖z‖)]
  rw [inv_mul_le_iff₀ (by positivity)]
  simp

lemma rt_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : rt z = z := by
  rw [mem_closedBall_zero_iff] at hz
  simp [rt, max_eq_left hz]

lemma rt_rt (z : ℂ) : rt (rt z) = rt z := rt_eq (rt_mem z)

/-! ### Smooth maps on the closed disk -/

lemma uniqueDiffOn_cb : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

lemma iter_eq {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedFDerivWithin ℝ j v (closedBall 0 1) z = iteratedFDeriv ℝ j v z :=
  iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_cb
    ((hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (by exact_mod_cast le_top))
    (ball_subset_closedBall hz)

lemma contAt {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ j v z :=
  (hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (by exact_mod_cast le_top)

lemma contOn_iter {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) :
    ContinuousOn (iteratedFDerivWithin ℝ j v (closedBall 0 1)) (closedBall 0 1) :=
  hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_cb

lemma memLp_iter {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) :
    MemLp (iteratedFDeriv ℝ j v) 4 diskMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contOn_iter hv j)
  have hco : ContinuousOn (iteratedFDeriv ℝ j v) (ball 0 1) :=
    ((contOn_iter hv j).mono ball_subset_closedBall).congr fun z hz => (iter_eq hv j hz).symm
  refine MemLp.of_bound (hco.aestronglyMeasurable measurableSet_ball) C ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
  rw [← iter_eq hv j hz]
  exact hC z (ball_subset_closedBall hz)

lemma memLp_val {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    MemLp v 4 diskMeasure := by
  have h := memLp_iter hv 0
  refine h.of_le ?_ ?_
  · exact (hv.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  · exact Eventually.of_forall fun z => by simp [norm_iteratedFDeriv_zero]

lemma diskLpOrZero_eq {X : Type*} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 diskMeasure) :
    diskLpOrZero f = hf.toLp f := dif_pos hf

lemma diskLpOrZero_add {X : Type*} [NormedAddCommGroup X] {f g h : ℂ → X}
    (hf : MemLp f 4 diskMeasure) (hg : MemLp g 4 diskMeasure)
    (hh : ∀ z ∈ ball (0 : ℂ) 1, h z = f z + g z) :
    diskLpOrZero h = diskLpOrZero f + diskLpOrZero g := by
  have hae : h =ᵐ[diskMeasure] f + g := ae_restrict_of_forall_mem measurableSet_ball hh
  have hm : MemLp h 4 diskMeasure := (hf.add hg).ae_eq hae.symm
  rw [diskLpOrZero_eq hf, diskLpOrZero_eq hg, diskLpOrZero_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hae] with z a b c d e
  rw [a, d, Pi.add_apply, b, c, e, Pi.add_apply]

lemma diskLpOrZero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f h : ℂ → X} (r : ℝ)
    (hf : MemLp f 4 diskMeasure) (hh : ∀ z ∈ ball (0 : ℂ) 1, h z = r • f z) :
    diskLpOrZero h = r • diskLpOrZero f := by
  have hae : h =ᵐ[diskMeasure] r • f := ae_restrict_of_forall_mem measurableSet_ball hh
  have hm : MemLp h 4 diskMeasure := (hf.const_smul r).ae_eq hae.symm
  rw [diskLpOrZero_eq hf, diskLpOrZero_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hae] with z a b c d
  rw [a, c, Pi.smul_apply, b, d, Pi.smul_apply]

/-- The smooth maps on the closed disk. -/
def Sm : Set (ℂ → V 1) := {v | ContDiffOn ℝ ∞ v (closedBall 0 1)}

lemma jet2_add {v w : ℂ → V 1} (hv : v ∈ Sm) (hw : w ∈ Sm) :
    diskJet2 (v + w) = diskJet2 v + diskJet2 w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact diskLpOrZero_add (memLp_val hv) (memLp_val hw) fun z _ => rfl
  · exact diskLpOrZero_add (memLp_iter hv 1) (memLp_iter hw 1) fun z hz =>
      iteratedFDeriv_add_apply (contAt hv 1 hz) (contAt hw 1 hz)
  · exact diskLpOrZero_add (memLp_iter hv 2) (memLp_iter hw 2) fun z hz =>
      iteratedFDeriv_add_apply (contAt hv 2 hz) (contAt hw 2 hz)

lemma jet2_smul (r : ℝ) {v : ℂ → V 1} (hv : v ∈ Sm) : diskJet2 (r • v) = r • diskJet2 v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact diskLpOrZero_smul r (memLp_val hv) fun z _ => rfl
  · exact diskLpOrZero_smul r (memLp_iter hv 1) fun z hz =>
      iteratedFDeriv_const_smul_apply (contAt hv 1 hz)
  · exact diskLpOrZero_smul r (memLp_iter hv 2) fun z hz =>
      iteratedFDeriv_const_smul_apply (contAt hv 2 hz)

lemma jet2_zero : diskJet2 (0 : ℂ → V 1) = 0 := by
  have h := jet2_smul 0 (show (0 : ℂ → V 1) ∈ Sm from contDiffOn_const)
  simpa using h

/-- Every element of the span of jets of tangent sections is the jet of a smooth map. -/
lemma mem_span_jet2 (e : ℂ → V 1) (c₀ : ℝ → ℂ) {y : DiskJet2}
    (hy : y ∈ Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀)) :
    ∃ v ∈ Sm, y = diskJet2 v := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  | zero => exact ⟨0, contDiffOn_const, jet2_zero.symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨w, hw, rfl⟩ := ih'
    exact ⟨v + w, hv.add hw, (jet2_add hv hw).symm⟩
  | smul r y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨r • v, hv.const_smul r, (jet2_smul r hv).symm⟩

/-! ### The Morrey bound for smooth maps -/

lemma eLpNorm_le_norm {X : Type*} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 diskMeasure) :
    eLpNorm f 4 diskMeasure = ENNReal.ofReal ‖diskLpOrZero f‖ := by
  rw [diskLpOrZero_eq hf, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

lemma sobolev_le {v : ℂ → V 1} (hv : v ∈ Sm) :
    DbarRegularity.sobolevNorm 2 4 (ball 0 1) v ≤ 3 * ENNReal.ofReal ‖diskJet2 v‖ := by
  have h0 : eLpNorm (iteratedFDeriv ℝ 0 v) 4 diskMeasure = ENNReal.ofReal ‖(diskJet2 v).1‖ := by
    rw [eLpNorm_congr_norm_ae (g := v) (Eventually.of_forall fun z => norm_iteratedFDeriv_zero)]
    exact eLpNorm_le_norm (memLp_val hv)
  have h1 : eLpNorm (iteratedFDeriv ℝ 1 v) 4 diskMeasure = ENNReal.ofReal ‖(diskJet2 v).2.1‖ :=
    eLpNorm_le_norm (memLp_iter hv 1)
  have h2 : eLpNorm (iteratedFDeriv ℝ 2 v) 4 diskMeasure = ENNReal.ofReal ‖(diskJet2 v).2.2‖ :=
    eLpNorm_le_norm (memLp_iter hv 2)
  have n1 : ‖(diskJet2 v).1‖ ≤ ‖diskJet2 v‖ := norm_fst_le _
  have n2 : ‖(diskJet2 v).2.1‖ ≤ ‖diskJet2 v‖ := (norm_fst_le _).trans (norm_snd_le _)
  have n3 : ‖(diskJet2 v).2.2‖ ≤ ‖diskJet2 v‖ := (norm_snd_le _).trans (norm_snd_le _)
  simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2]
  have := add_le_add (add_le_add (ENNReal.ofReal_le_ofReal n1) (ENNReal.ofReal_le_ofReal n2))
    (ENNReal.ofReal_le_ofReal n3)
  refine this.trans (le_of_eq ?_)
  ring

lemma sobolev1_le {v : ℂ → V 1} :
    DbarRegularity.sobolevNorm 1 4 (ball 0 1) v ≤ DbarRegularity.sobolevNorm 2 4 (ball 0 1) v := by
  simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact le_add_right le_rfl

/-- The value-and-derivative function of a smooth map, pulled back by the retraction. -/
def fv (v : ℂ → V 1) (z : ℂ) : V 1 × L1 :=
  (v (rt z), iteratedFDerivWithin ℝ 1 v (closedBall 0 1) (rt z))

lemma morrey : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Sm, ∀ z, ‖fv v z‖ ≤ K * ‖diskJet2 v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_sobolevNorm_closedBall (E := V 1) 4 (by norm_num)
    (by simp)
  refine ⟨6 * C, by positivity, fun v hv z => ?_⟩
  have hv2 : ContDiffOn ℝ 2 v (closedBall 0 1) := by simpa using contDiffOn_infty.1 hv 2
  obtain ⟨a, b⟩ := hC v hv2 (rt z) (rt_mem z)
  have hs := sobolev_le hv
  have key : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤
      ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 4 (ball 0 1) v →
      t ≤ 3 * C * ‖diskJet2 v‖ := by
    intro t ht h
    have h' : ENNReal.ofReal t ≤ ENNReal.ofReal (3 * C * ‖diskJet2 v‖) := by
      calc ENNReal.ofReal t ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 4 (ball 0 1) v := h
        _ ≤ ENNReal.ofReal C * (3 * ENNReal.ofReal ‖diskJet2 v‖) := by gcongr
        _ = ENNReal.ofReal (3 * C * ‖diskJet2 v‖) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
  have ha := key _ (norm_nonneg _) (a.trans (by gcongr; exact sobolev1_le))
  have hb := key _ (norm_nonneg _) b
  rw [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) v (uniqueDiffOn_cb _ (rt_mem z))] at hb
  calc ‖fv v z‖ ≤ ‖v (rt z)‖ + ‖iteratedFDerivWithin ℝ 1 v (closedBall 0 1) (rt z)‖ :=
        norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩
    _ ≤ 3 * C * ‖diskJet2 v‖ + 3 * C * ‖diskJet2 v‖ := add_le_add ha hb
    _ = 6 * C * ‖diskJet2 v‖ := by ring

end DNU

end

end FiniteEnergyPlane

/-!
# D-N child U, part 2: the representative map
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

noncomputable section

namespace DNU

def morK : ℝ := Classical.choose morrey

lemma morK_nonneg : 0 ≤ morK := (Classical.choose_spec morrey).1

lemma morK_spec {v : ℂ → V 1} (hv : v ∈ Sm) (z : ℂ) : ‖fv v z‖ ≤ morK * ‖diskJet2 v‖ :=
  (Classical.choose_spec morrey).2 v hv z

lemma continuous_fv {v : ℂ → V 1} (hv : v ∈ Sm) : Continuous (fv v) :=
  (hv.continuousOn.comp_continuous continuous_rt rt_mem).prodMk
    ((contOn_iter hv 1).comp_continuous continuous_rt rt_mem)

/-- The bounded continuous function of a smooth map. -/
def Fb (v : ℂ → V 1) (hv : v ∈ Sm) : ℂ →ᵇ V 1 × L1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fv v) (continuous_fv hv) _ (morK_spec hv)

lemma Fb_apply {v : ℂ → V 1} (hv : v ∈ Sm) (z : ℂ) : Fb v hv z = fv v z := rfl

lemma jet2_sub {v w : ℂ → V 1} (hv : v ∈ Sm) (hw : w ∈ Sm) :
    diskJet2 (v - w) = diskJet2 v - diskJet2 w := by
  have hw' : (-1 : ℝ) • w ∈ Sm :=
    show ContDiffOn ℝ ∞ (fun y => (-1 : ℝ) • w y) (closedBall 0 1) from hw.const_smul _
  have h := jet2_add hv hw'
  rw [jet2_smul _ hw] at h
  simpa [sub_eq_add_neg] using h

lemma fv_sub {v w : ℂ → V 1} (hv : v ∈ Sm) (hw : w ∈ Sm) (z : ℂ) :
    fv (v - w) z = fv v z - fv w z := by
  simp only [fv, Pi.sub_apply, Prod.mk_sub_mk]
  congr 1
  exact iteratedFDerivWithin_sub_apply ((hv.contDiffWithinAt (rt_mem z)).of_le (by exact_mod_cast le_top))
    ((hw.contDiffWithinAt (rt_mem z)).of_le (by exact_mod_cast le_top)) uniqueDiffOn_cb (rt_mem z)

lemma dist_Fb_le {v w : ℂ → V 1} (hv : v ∈ Sm) (hw : w ∈ Sm) :
    dist (Fb v hv) (Fb w hw) ≤ morK * dist (diskJet2 v) (diskJet2 w) := by
  rw [BoundedContinuousFunction.dist_le (by have := morK_nonneg; positivity)]
  intro z
  rw [dist_eq_norm, dist_eq_norm, Fb_apply, Fb_apply, ← fv_sub hv hw, ← jet2_sub hv hw]
  exact morK_spec (hv.sub hw) z

lemma fv_ball {v : ℂ → V 1} (hv : v ∈ Sm) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fv v z = (v z, iteratedFDeriv ℝ 1 v z) := by
  simp only [fv, rt_eq (ball_subset_closedBall hz), iter_eq hv 1 hz]

lemma jet2_fst_ae {v : ℂ → V 1} (hv : v ∈ Sm) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v := by
  show ((diskLpOrZero v : DiskLp (V 1)) : ℂ → V 1) =ᵐ[diskMeasure] v
  rw [diskLpOrZero_eq (memLp_val hv)]
  exact (memLp_val hv).coeFn_toLp

lemma jet2_snd_ae {v : ℂ → V 1} (hv : v ∈ Sm) :
    ((diskJet2 v).2.1 : ℂ → L1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v := by
  show ((diskLpOrZero (iteratedFDeriv ℝ 1 v) : DiskLp L1) : ℂ → L1) =ᵐ[diskMeasure] _
  rw [diskLpOrZero_eq (memLp_iter hv 1)]
  exact (memLp_iter hv 1).coeFn_toLp

/-- First and second component in `L⁴` of a bounded continuous function. -/
def P1 : (ℂ →ᵇ V 1 × L1) →L[ℝ] DiskLp (V 1) :=
  (ContinuousLinearMap.compLpL 4 diskMeasure (ContinuousLinearMap.fst ℝ (V 1) L1)).comp
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ)

def P2 : (ℂ →ᵇ V 1 × L1) →L[ℝ] DiskLp L1 :=
  (ContinuousLinearMap.compLpL 4 diskMeasure (ContinuousLinearMap.snd ℝ (V 1) L1)).comp
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ)

lemma P1_ae (F : ℂ →ᵇ V 1 × L1) : (P1 F : ℂ → V 1) =ᵐ[diskMeasure] fun z => (F z).1 := by
  have h1 := (ContinuousLinearMap.fst ℝ (V 1) L1).coeFn_compLpL (μ := diskMeasure) (p := 4)
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ F)
  have h2 := BoundedContinuousFunction.coeFn_toLp (E := V 1 × L1) 4 diskMeasure ℝ F
  filter_upwards [h1, h2] with z a b
  show (((ContinuousLinearMap.fst ℝ (V 1) L1).compLpL 4 diskMeasure
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ F) : DiskLp (V 1)) : ℂ → V 1) z = _
  rw [a, b]
  rfl

lemma P2_ae (F : ℂ →ᵇ V 1 × L1) : (P2 F : ℂ → L1) =ᵐ[diskMeasure] fun z => (F z).2 := by
  have h1 := (ContinuousLinearMap.snd ℝ (V 1) L1).coeFn_compLpL (μ := diskMeasure) (p := 4)
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ F)
  have h2 := BoundedContinuousFunction.coeFn_toLp (E := V 1 × L1) 4 diskMeasure ℝ F
  filter_upwards [h1, h2] with z a b
  show (((ContinuousLinearMap.snd ℝ (V 1) L1).compLpL 4 diskMeasure
    (BoundedContinuousFunction.toLp 4 diskMeasure ℝ F) : DiskLp (L1)) : ℂ → L1) z = _
  rw [a, b]
  rfl

lemma P1_Fb {v : ℂ → V 1} (hv : v ∈ Sm) : P1 (Fb v hv) = (diskJet2 v).1 := by
  refine Lp.ext ?_
  have hb : ∀ᵐ z ∂diskMeasure, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  filter_upwards [P1_ae (Fb v hv), jet2_fst_ae hv, hb] with z a b c
  rw [a, b, Fb_apply, fv_ball hv c]

lemma P2_Fb {v : ℂ → V 1} (hv : v ∈ Sm) : P2 (Fb v hv) = (diskJet2 v).2.1 := by
  refine Lp.ext ?_
  have hb : ∀ᵐ z ∂diskMeasure, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  filter_upwards [P2_ae (Fb v hv), jet2_snd_ae hv, hb] with z a b c
  rw [a, b, Fb_apply, fv_ball hv c]

/-- Existence of the continuous representative. -/
lemma rep_exists (e : ℂ → V 1) (c₀ : ℝ → ℂ) (x : DiskJet2) (hx : x ∈ diskW2p e c₀) :
    ∃ f : ℂ → V 1 × L1, Continuous f ∧ (∀ z, f (rt z) = f z) ∧ (∀ z, ‖f z‖ ≤ morK * ‖x‖) ∧
      ∀ᵐ z ∂diskMeasure, f z = ((x.1 : ℂ → V 1) z, (x.2.1 : ℂ → L1) z) := by
  have hx' : x ∈ closure (Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀) : Set DiskJet2) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv hyv using fun n => mem_span_jet2 e c₀ (hy n)
  let Fn : ℕ → (ℂ →ᵇ V 1 × L1) := fun n => Fb (v n) (hv n)
  have hK := morK_nonneg
  have hcy : CauchySeq Fn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyx.cauchySeq (ε / (morK + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := dist_Fb_le (hv m) (hv n)
    rw [← hyv m, ← hyv n] at h1
    have h2 := hN m hm n hn
    calc dist (Fn m) (Fn n) ≤ morK * dist (y m) (y n) := h1
      _ ≤ morK * (ε / (morK + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcy
  have hpt : ∀ z, Tendsto (fun n => Fn n z) atTop (𝓝 (F z)) := fun z =>
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hF).tendsto_at z
  refine ⟨F, F.continuous, fun z => ?_, fun z => ?_, ?_⟩
  · refine tendsto_nhds_unique (hpt (rt z)) ?_
    refine (hpt z).congr fun n => ?_
    show fv (v n) z = fv (v n) (rt z)
    simp only [fv, rt_rt]
  · refine le_of_tendsto_of_tendsto' ((hpt z).norm) ((hyx.norm).const_mul morK) fun n => ?_
    have := morK_spec (hv n) z
    rw [← hyv n] at this
    exact this
  · have h1 : P1 F = x.1 := by
      refine tendsto_nhds_unique ((P1.continuous.tendsto F).comp hF) ?_
      refine ((continuous_fst.tendsto x).comp hyx).congr fun n => ?_
      simp only [Function.comp_apply, Fn, P1_Fb, hyv n]
    have h2 : P2 F = x.2.1 := by
      refine tendsto_nhds_unique ((P2.continuous.tendsto F).comp hF) ?_
      refine (((continuous_fst.comp continuous_snd).tendsto x).comp hyx).congr fun n => ?_
      simp only [Function.comp_apply, Fn, P2_Fb, hyv n]
    filter_upwards [P1_ae F, P2_ae F] with z a b
    rw [← h1, ← h2, a, b]

end DNU

end

end FiniteEnergyPlane

/-!
# D-N child U, part 3: the continuous linear map
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

noncomputable section

namespace DNU

/-- Continuous `rt`-invariant maps that agree a.e. on the disk are equal. -/
lemma eq_of_rt_ae {f g : ℂ → V 1 × L1} (hf : Continuous f) (hg : Continuous g)
    (hfr : ∀ z, f (rt z) = f z) (hgr : ∀ z, g (rt z) = g z) (h : f =ᵐ[diskMeasure] g) : f = g := by
  have h1 : EqOn f g (ball 0 1) :=
    Measure.eqOn_open_of_ae_eq h isOpen_ball hf.continuousOn hg.continuousOn
  have h2 : EqOn f g (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact h1.of_subset_closure hf.continuousOn hg.continuousOn subset_closure subset_rfl
  funext z
  rw [← hfr z, ← hgr z]
  exact h2 (rt_mem z)

variable {e : ℂ → V 1} {c₀ : ℝ → ℂ}

def rep (x : diskW2p e c₀) : ℂ → V 1 × L1 := Classical.choose (rep_exists e c₀ x x.2)

lemma rep_spec (x : diskW2p e c₀) :
    Continuous (rep x) ∧ (∀ z, rep x (rt z) = rep x z) ∧ (∀ z, ‖rep x z‖ ≤ morK * ‖x‖) ∧
      ∀ᵐ z ∂diskMeasure, rep x z =
        (((x : DiskJet2).1 : ℂ → V 1) z, ((x : DiskJet2).2.1 : ℂ → L1) z) :=
  Classical.choose_spec (rep_exists e c₀ x x.2)

set_option maxHeartbeats 1000000 in
lemma rep_add (x y : diskW2p e c₀) : rep (x + y) = rep x + rep y := by
  refine eq_of_rt_ae (rep_spec _).1 ((rep_spec x).1.add (rep_spec y).1) (rep_spec _).2.1
    (fun z => by rw [Pi.add_apply, Pi.add_apply, (rep_spec x).2.1, (rep_spec y).2.1]) ?_
  have ha := Lp.coeFn_add ((x : DiskJet2).1) ((y : DiskJet2).1)
  have hb := Lp.coeFn_add ((x : DiskJet2).2.1) ((y : DiskJet2).2.1)
  have e1 : ((x + y : diskW2p e c₀) : DiskJet2).1 = (x : DiskJet2).1 + (y : DiskJet2).1 := rfl
  have e2 : ((x + y : diskW2p e c₀) : DiskJet2).2.1 = (x : DiskJet2).2.1 + (y : DiskJet2).2.1 :=
    rfl
  filter_upwards [(rep_spec (x + y)).2.2.2, (rep_spec x).2.2.2, (rep_spec y).2.2.2, ha, hb]
    with z a b c d f
  rw [a, Pi.add_apply, b, c, e1, e2, Prod.mk_add_mk]
  exact Prod.ext d f

set_option maxHeartbeats 1000000 in
lemma rep_smul (r : ℝ) (x : diskW2p e c₀) : rep (r • x) = r • rep x := by
  refine eq_of_rt_ae (rep_spec _).1 ((rep_spec x).1.const_smul r) (rep_spec _).2.1
    (fun z => by rw [Pi.smul_apply, Pi.smul_apply, (rep_spec x).2.1]) ?_
  have ha := Lp.coeFn_smul r ((x : DiskJet2).1)
  have hb := Lp.coeFn_smul r ((x : DiskJet2).2.1)
  have e1 : ((r • x : diskW2p e c₀) : DiskJet2).1 = r • (x : DiskJet2).1 := rfl
  have e2 : ((r • x : diskW2p e c₀) : DiskJet2).2.1 = r • (x : DiskJet2).2.1 := rfl
  filter_upwards [(rep_spec (r • x)).2.2.2, (rep_spec x).2.2.2, ha, hb] with z a b d f
  rw [a, Pi.smul_apply, b, e1, e2, Prod.smul_mk]
  exact Prod.ext d f

def Ub (x : diskW2p e c₀) : ℂ →ᵇ V 1 × L1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (rep x) (rep_spec x).1 _ (rep_spec x).2.2.1

def Ul : diskW2p e c₀ →ₗ[ℝ] (ℂ →ᵇ V 1 × L1) where
  toFun := Ub
  map_add' x y := BoundedContinuousFunction.ext fun z => by
    simp [Ub, rep_add]
  map_smul' r x := BoundedContinuousFunction.ext fun z => by
    simp [Ub, rep_smul]

def Uc (e : ℂ → V 1) (c₀ : ℝ → ℂ) : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × L1) where
  toLinearMap := Ul (e := e) (c₀ := c₀)
  cont := AddMonoidHomClass.continuous_of_bound (Ul (e := e) (c₀ := c₀)) morK fun x =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (by have := morK_nonneg; positivity) (rep_spec x).2.2.1

lemma Uc_apply (x : diskW2p e c₀) (z : ℂ) : Uc e c₀ x z = rep x z := rfl

theorem exists_clm_boundedContinuous_rep_diskW2p_aux (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × (ℂ [×1]→L[ℝ] V 1)), ∀ x : diskW2p e c₀,
      ∀ᵐ z ∂diskMeasure, U x z = ((x : DiskJet2).1 z, (x : DiskJet2).2.1 z) := by
  refine ⟨Uc e c₀, fun x => ?_⟩
  filter_upwards [(rep_spec x).2.2.2] with z hz
  rw [Uc_apply]
  exact hz

end DNU

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped BoundedContinuousFunction

theorem solution (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × (ℂ [×1]→L[ℝ] V 1)), ∀ x : diskW2p e c₀,
      ∀ᵐ z ∂diskMeasure, U x z = ((x : DiskJet2).1 z, (x : DiskJet2).2.1 z) :=
  FiniteEnergyPlane.DNU.exists_clm_boundedContinuous_rep_diskW2p_aux e c₀
