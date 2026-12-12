-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P05.multiplication_spectral_properties
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:52:06.485396+00:00
-- url     : https://prove2.me/submissions/26c2bdf6-f5c7-474a-8276-99ba050e0872

import Definitions.hex_40.hex_f0.Def_QAlgorithms_Papers_Independent_Claimed50_P05

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace QAlgorithms.Papers.Independent.Claimed50.P05

attribute [local instance] Classical.propDecidable

variable {k X : Type*} [RCLike k] [MeasurableSpace X]
variable {μ : Measure X}

local notation "L²" => Lp k 2 μ

private theorem mul_mem {a : Symbol X k} {f g : L²} :
    (f, g) ∈ multiplication μ a ↔ ∀ᵐ x ∂μ, g x = a.val x * f x := Iff.rfl

private theorem mul_output_unique {a : Symbol X k} {f g h : L²}
    (hg : (f, g) ∈ multiplication μ a) (hh : (f, h) ∈ multiplication μ a) : g = h :=
  Lp.ext (by
    filter_upwards [mul_mem.mp hg, mul_mem.mp hh] with x hx hy
    exact hx.trans hy.symm)

private theorem mul_ae_congr {a b : Symbol X k}
    (hab : ∀ᵐ x ∂μ, a.val x = b.val x) : multiplication μ a = multiplication μ b := by
  apply Set.ext
  rintro ⟨f, g⟩
  simp only [mul_mem]
  exact eventually_congr (hab.mono fun x hx => by rw [hx])

private theorem graph_mul_zero (a : Symbol X k) : ((0, 0) : L² × L²) ∈ multiplication μ a := by
  apply mul_mem.mpr
  filter_upwards [Lp.coeFn_zero k 2 μ] with x hx
  change (0 : L²) x = 0 at hx
  rw [hx, mul_zero]

private theorem graph_mul_add {a : Symbol X k} {f g u v : L²}
    (hfg : (f, g) ∈ multiplication μ a) (huv : (u, v) ∈ multiplication μ a) :
    (f + u, g + v) ∈ multiplication μ a := by
  apply mul_mem.mpr
  filter_upwards [mul_mem.mp hfg, mul_mem.mp huv, Lp.coeFn_add f u, Lp.coeFn_add g v]
    with x hfgx huvx hfu hgv
  change (f + u) x = f x + u x at hfu
  change (g + v) x = g x + v x at hgv
  rw [hfu, hgv, hfgx, huvx, mul_add]

private theorem mul_smul {a : Symbol X k} {f g : L²} (c : k)
    (hfg : (f, g) ∈ multiplication μ a) : (c • f, c • g) ∈ multiplication μ a := by
  apply mul_mem.mpr
  filter_upwards [mul_mem.mp hfg, Lp.coeFn_smul c f, Lp.coeFn_smul c g] with x hfgx hf hg
  change (c • f) x = c * f x at hf
  change (c • g) x = c * g x at hg
  rw [hf, hg, hfgx]
  ring

private theorem mul_norm_le {a : Symbol X k} {f g : L²} {c : ℝ}
    (hfg : (f, g) ∈ multiplication μ a)
    (h : ∀ᵐ x ∂μ, ‖a.val x‖ * ‖f x‖ ≤ c * ‖f x‖) : ‖g‖ ≤ c * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mul_mem.mp hfg, h] with x hx hbound
  simpa only [hx, norm_mul] using hbound

private theorem exists_mul_output {a : Symbol X k} (f : L²) {c : ℝ}
    (h : ∀ᵐ x ∂μ, ‖a.val x‖ * ‖f x‖ ≤ c * ‖f x‖) :
    ∃ g, (f, g) ∈ multiplication μ a := by
  have hm : MemLp (fun x => a.val x * f x) 2 μ := by
    refine (Lp.memLp f).of_le_mul (c := c) (a.property.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    simpa only [norm_mul] using h
  exact ⟨hm.toLp _, mul_mem.mpr hm.coeFn_toLp⟩

private theorem bounded_mul_graph {a : Symbol X k} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ᵐ x ∂μ, ‖a.val x‖ ≤ c) :
    ∃ T : L² →L[k] L², multiplication μ a = boundedGraph T ∧ ‖T‖ ≤ c := by
  have h f : ∀ᵐ x ∂μ, ‖a.val x‖ * ‖(f : L²) x‖ ≤ c * ‖f x‖ :=
    ha.mono fun x hx => mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  choose F hF using fun f : L² => exists_mul_output f (h f)
  let L : L² →ₗ[k] L² :=
    { toFun := F
      map_add' := fun f g => mul_output_unique (hF _) (graph_mul_add (hF f) (hF g))
      map_smul' := fun d f => mul_output_unique (hF _) (mul_smul d (hF f)) }
  let T := L.mkContinuous c fun f => mul_norm_le (hF f) (h f)
  have hT (f : L²) : (f, T f) ∈ multiplication μ a := hF f
  refine ⟨T, ?_, T.opNorm_le_bound hc fun f => mul_norm_le (hT f) (h f)⟩
  apply Set.ext
  rintro ⟨f, g⟩
  change (f, g) ∈ multiplication μ a ↔ g = T f
  exact ⟨fun hg => mul_output_unique hg (hT f), fun hg => hg ▸ hT f⟩

private theorem finite_subset (hμ : Semifinite μ) {s : Set X} (hs : MeasurableSet s)
    (hp : μ s ≠ 0) : ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t ≠ ⊤ := by
  by_cases ht : μ s = ⊤
  · obtain ⟨t, htm, hts, htp, htf⟩ := hμ s hs ht
    exact ⟨t, hts, htm, ne_of_gt htp, ne_of_lt htf⟩
  · exact ⟨s, Subset.rfl, hs, hp, ht⟩

private theorem indicator_nonzero {t : Set X} (ht : MeasurableSet t) (htf : μ t ≠ ⊤)
    (htp : μ t ≠ 0) : (indicatorConstLp 2 ht htf (1 : k)) ≠ 0 := by
  intro h
  have heq := indicatorConstLp_coeFn_mem (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))
  rw [h] at heq
  apply htp
  suffices hnt : ∀ᵐ x ∂μ, x ∉ t by simpa using ae_iff.mp hnt
  filter_upwards [heq, Lp.coeFn_zero k 2 μ] with x hx hzero hxt
  change (0 : L²) x = 0 at hzero
  exact zero_ne_one (hzero.symm.trans (hx hxt))

private theorem indicator_output {a : Symbol X k} {t : Set X} (ht : MeasurableSet t)
    (htf : μ t ≠ ⊤) {c : ℝ} (ha : ∀ x ∈ t, ‖a.val x‖ ≤ c) :
    ∃ g, (indicatorConstLp 2 ht htf (1 : k), g) ∈ multiplication μ a := by
  apply exists_mul_output (c := c)
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))]
    with x hx
  by_cases hxt : x ∈ t
  · simpa [hx, hxt] using ha x hxt
  · simp [hx, hxt]

private theorem graph_inclusion_ae (hμ : Semifinite μ) {a b : Symbol X k}
    (h : multiplication μ a ⊆ multiplication μ b) : ∀ᵐ x ∂μ, a.val x = b.val x := by
  have ha := a.property
  have hb := b.property
  let s (n : ℕ) : Set X := {x | ‖a.val x‖ ≤ (n : ℝ) ∧ a.val x ≠ b.val x}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le ha.norm measurable_const).inter (measurableSet_eq_fun ha hb).compl
  have hn (n : ℕ) : ∀ᵐ x ∂μ, x ∉ s n := by
    apply ae_iff.mpr
    change μ {x | ¬ x ∉ s n} = 0
    simp only [not_not, ofPred_mem_eq]
    by_contra hne
    obtain ⟨t, hts, ht, htp, htf⟩ := finite_subset hμ (hs n) hne
    obtain ⟨g, hg⟩ := indicator_output ht htf fun x hx => (hts hx).1
    apply htp
    have hnt : ∀ᵐ x ∂μ, x ∉ t := by
      filter_upwards [mul_mem.mp hg, mul_mem.mp (h hg),
        indicatorConstLp_coeFn_mem (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))]
        with x hax hbx hfx hxt
      apply (hts hxt).2
      simpa only [hfx hxt, mul_one] using hax.symm.trans hbx
    simpa using ae_iff.mp hnt
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_ge ‖a.val x‖
  exact not_ne_iff.mp fun hne => hx n ⟨hn', hne⟩

private theorem injective_mul_iff (hμ : Semifinite μ) (a : Symbol X k) :
    InjectiveOperator (multiplication μ a) ↔ μ {x | a.val x = 0} = 0 := by
  constructor
  · intro hinj
    by_contra hne
    obtain ⟨t, hts, ht, htp, htf⟩ := finite_subset hμ
      (measurableSet_eq_fun a.property measurable_const) hne
    apply indicator_nonzero (k := k) ht htf htp
    refine hinj _ _ _ (mul_mem.mpr ?_) (graph_mul_zero a)
    filter_upwards [Lp.coeFn_zero k 2 μ,
      indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))]
      with x hz hf
    change (0 : L²) x = 0 at hz
    by_cases hx : x ∈ t
    · have ha : a.val x = 0 := hts hx
      rw [hz, ha, zero_mul]
    · change (indicatorConstLp 2 ht htf (1 : k)) x = _ at hf
      rw [hz, hf, Set.indicator_of_notMem hx, mul_zero]
  · intro h f g y hf hg
    apply Lp.ext
    have hn : ∀ᵐ x ∂μ, a.val x ≠ 0 := ae_iff.mpr (by simpa using h)
    filter_upwards [mul_mem.mp hf, mul_mem.mp hg, hn] with x hfx hgx hx
    exact mul_left_cancel₀ hx (hfx.symm.trans hgx)

private theorem inverse_mul {a : Symbol X k} (ha : ∀ᵐ x ∂μ, a.val x ≠ 0) :
    inverse (multiplication μ a) = multiplication μ (reciprocal a) := by
  apply Set.ext
  rintro ⟨f, g⟩
  change (g, f) ∈ multiplication μ a ↔ (f, g) ∈ multiplication μ (reciprocal a)
  simp only [mul_mem]
  apply eventually_congr
  filter_upwards [ha] with x hx
  change (f x = a.val x * g x) ↔ (g x = (a.val x)⁻¹ * f x)
  rw [eq_inv_mul_iff_mul_eq₀ hx, eq_comm]

private theorem mul_norm_lower {a : Symbol X k} {f g : L²} {c : ℝ} (hc : 0 ≤ c)
    (hfg : (f, g) ∈ multiplication μ a)
    (h : ∀ᵐ x ∂μ, c * ‖f x‖ ≤ ‖a.val x‖ * ‖f x‖) : c * ‖f‖ ≤ ‖g‖ := by
  have hlen : ‖(c : k) • f‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mul_mem.mp hfg, Lp.coeFn_smul (c : k) f, h] with x hg hf hle
    change ((c : k) • f) x = (c : k) * f x at hf
    rw [hf, hg, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hc]
    exact hle
  simpa only [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc] using hlen

private theorem mul_bound_of_graph (hμ : Semifinite μ) {a : Symbol X k}
    (T : L² →L[k] L²) (hT : multiplication μ a = boundedGraph T) :
    ∀ᵐ x ∂μ, ‖a.val x‖ ≤ ‖T‖ := by
  let s (n : ℕ) : Set X := {x | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ ‖a.val x‖}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le measurable_const a.property.norm
  have hn (n : ℕ) : ∀ᵐ x ∂μ, x ∉ s n := by
    apply ae_iff.mpr
    change μ {x | ¬ x ∉ s n} = 0
    simp only [not_not, ofPred_mem_eq]
    by_contra hne
    obtain ⟨t, hts, ht, htp, htf⟩ := finite_subset hμ (hs n) hne
    let f : L² := indicatorConstLp 2 ht htf (1 : k)
    have hf : 0 < ‖f‖ := norm_pos_iff.mpr (indicator_nonzero ht htf htp)
    have hfg : (f, T f) ∈ multiplication μ a := by rw [hT]; rfl
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlo := mul_norm_lower (le_of_lt (add_pos_of_nonneg_of_pos (norm_nonneg T) hpos)) hfg
      (show ∀ᵐ x ∂μ, (‖T‖ + 1 / ((n : ℝ) + 1)) * ‖f x‖ ≤ ‖a.val x‖ * ‖f x‖ by
        filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := ht) (hμs := htf)
          (c := (1 : k))] with x hx
        by_cases hxt : x ∈ t
        · exact mul_le_mul_of_nonneg_right (show ‖T‖ + 1 / ((n : ℝ) + 1) ≤ ‖a.val x‖ from hts hxt) (norm_nonneg _)
        · change x ∉ t → f x = 0 at hx
          simp [hx hxt])
    have hle := (mul_le_mul_iff_left₀ hf).mp (hlo.trans (T.le_opNorm f))
    linarith
  filter_upwards [ae_all_iff.mpr hn] with x hx
  by_contra hle
  have hpos : 0 < ‖a.val x‖ - ‖T‖ := sub_pos.mpr (lt_of_not_ge hle)
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
  apply hx n
  change ‖T‖ + 1 / ((n : ℝ) + 1) ≤ ‖a.val x‖
  linarith

private theorem mul_bounded_iff (hμ : Semifinite μ) (a : Symbol X k) :
    BoundedOperator (k := k) (multiplication μ a) ↔ EssentiallyBounded μ a := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨‖T‖, norm_nonneg _, mul_bound_of_graph hμ T hT⟩
  · rintro ⟨c, hc, ha⟩
    obtain ⟨T, hT, _⟩ := bounded_mul_graph hc ha
    exact ⟨T, hT⟩

private theorem mul_opNorm (hμ : Semifinite μ) (a : Symbol X k)
    (T : L² →L[k] L²) (hT : multiplication μ a = boundedGraph T) :
    ENNReal.ofReal ‖T‖ = essentialNorm μ a := by
  have hu : essentialNorm μ a ≤ ENNReal.ofReal ‖T‖ :=
    essSup_le_of_ae_le _ ((mul_bound_of_graph hμ T hT).mono fun _ hx =>
      ENNReal.ofReal_le_ofReal hx)
  have hfin : essentialNorm μ a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hae : ∀ᵐ x ∂μ, ‖a.val x‖ ≤ (essentialNorm μ a).toReal := by
    filter_upwards [ENNReal.ae_le_essSup (μ := μ) (fun x => ENNReal.ofReal ‖a.val x‖)] with x hx
    change ENNReal.ofReal ‖a.val x‖ ≤ essentialNorm μ a at hx
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((ENNReal.ofReal_toReal hfin).symm ▸ hx)
  apply le_antisymm _ hu
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply T.opNorm_le_bound ENNReal.toReal_nonneg
  intro f
  have hfg : (f, T f) ∈ multiplication μ a := by rw [hT]; rfl
  exact mul_norm_le hfg (hae.mono fun _ hx => mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem shift_mul (z : k) (a : Symbol X k) :
    resolventShift z (multiplication μ a) =
      multiplication μ (plus (constant z) (scalar (-1) a)) := by
  apply Set.ext
  rintro ⟨f, g⟩
  change (∃ u v : L², (∃ r : L², r = f ∧ u = z • r) ∧
    (∃ y : L², (f, y) ∈ multiplication μ a ∧ v = (-1 : k) • y) ∧ g = u + v) ↔ _
  constructor
  · rintro ⟨u, v, ⟨r, hr, hu⟩, ⟨y, hy, hv⟩, hg⟩
    subst r u v g
    apply mul_mem.mpr
    filter_upwards [mul_mem.mp hy, Lp.coeFn_add (z • f) ((-1 : k) • y),
      Lp.coeFn_smul z f, Lp.coeFn_smul (-1 : k) y] with x hxy hg hf hy'
    change (z • f + (-1 : k) • y) x = (z • f) x + ((-1 : k) • y) x at hg
    change (z • f) x = z * f x at hf
    change ((-1 : k) • y) x = (-1 : k) * y x at hy'
    change (z • f + (-1 : k) • y) x = (z + (-1 : k) * a.val x) * f x
    rw [hg, hf, hy', hxy]
    ring
  · intro hg
    let y := z • f - g
    refine ⟨z • f, (-1 : k) • y, ⟨f, rfl, rfl⟩, ⟨y, mul_mem.mpr ?_, rfl⟩, ?_⟩
    · filter_upwards [mul_mem.mp hg, Lp.coeFn_sub (z • f) g, Lp.coeFn_smul z f] with x hg' hy hf
      change g x = (z + (-1 : k) * a.val x) * f x at hg'
      change y x = (z • f) x - g x at hy
      change (z • f) x = z * f x at hf
      rw [hy, hf, hg']
      ring
    · simp [y]

private theorem in_approx_of_essential (hμ : Semifinite μ) {a : Symbol X k} {z : k}
    (hz : z ∈ measureEssentialRange μ a) :
    z ∈ approximateSpectrum (k := k) (multiplication μ a) := by
  intro ε hε
  let s : Set X := {x | ‖a.val x - z‖ ≤ ε / 2}
  have hs : MeasurableSet s := measurableSet_le (a.property.sub measurable_const).norm measurable_const
  obtain ⟨t, hts, ht, htp, htf⟩ := finite_subset hμ hs (hz (ε / 2) (half_pos hε))
  let f : L² := indicatorConstLp 2 ht htf (1 : k)
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr (indicator_nonzero ht htf htp)
  obtain ⟨g, hg⟩ := indicator_output ht htf (c := ε / 2 + ‖z‖) fun x hx =>
    calc
      ‖a.val x‖ = ‖a.val x - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖a.val x - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ε / 2 + ‖z‖ := add_le_add_left (show ‖a.val x - z‖ ≤ ε / 2 from hts hx) _
  have herr : ‖g - z • f‖ ≤ (ε / 2) * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mul_mem.mp hg, Lp.coeFn_sub g (z • f), Lp.coeFn_smul z f,
      indicatorConstLp_coeFn_notMem (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))]
      with x hg' hd hsm h0
    change g x = a.val x * f x at hg'
    change (g - z • f) x = g x - (z • f) x at hd
    change (z • f) x = z * f x at hsm
    rw [hd, hsm, hg', ← sub_mul, norm_mul]
    by_cases hx : x ∈ t
    · exact mul_le_mul_of_nonneg_right (show ‖a.val x - z‖ ≤ ε / 2 from hts hx) (norm_nonneg _)
    · change x ∉ t → f x = 0 at h0
      simp [h0 hx]
  let c : k := ((‖f‖⁻¹ : ℝ) : k)
  have hc : ‖c‖ = ‖f‖⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hf)]
  refine ⟨c • f, c • g, mul_smul c hg, ?_, ?_⟩
  · rw [norm_smul, hc, inv_mul_cancel₀ hf.ne']
  · rw [smul_comm z c f, ← smul_sub, norm_smul, hc]
    calc
      ‖f‖⁻¹ * ‖g - z • f‖ ≤ ‖f‖⁻¹ * ((ε / 2) * ‖f‖) :=
        mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hf.le)
      _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hf.ne', mul_one]
      _ < ε := half_lt_self hε

private theorem approx_subset_spectrum (a : Symbol X k) :
    approximateSpectrum (k := k) (multiplication μ a) ⊆
      spectrumOf (k := k) (multiplication μ a) := by
  intro z hz
  rintro ⟨T, hT⟩
  have hpos : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨f, g, hfg, hf, herr⟩ := hz ((‖T‖ + 1)⁻¹) (inv_pos.mpr hpos)
  have hshift : (z • f - g, f) ∈ inverse (resolventShift z (multiplication μ a)) := by
    exact ⟨z • f, (-1 : k) • g, ⟨f, rfl, rfl⟩, ⟨g, hfg, rfl⟩, by simp [sub_eq_add_neg]⟩
  rw [hT] at hshift
  change f = T (z • f - g) at hshift
  have heq : ‖z • f - g‖ = ‖g - z • f‖ := norm_sub_rev _ _
  have hle : 1 ≤ ‖T‖ * ‖z • f - g‖ := by
    calc
      1 = ‖f‖ := hf.symm
      _ = ‖T (z • f - g)‖ := congrArg norm hshift
      _ ≤ ‖T‖ * ‖z • f - g‖ := T.le_opNorm _
  have hsmall : (‖T‖ + 1) * ‖z • f - g‖ < 1 := by
    calc
      _ = (‖T‖ + 1) * ‖g - z • f‖ := by rw [heq]
      _ < (‖T‖ + 1) * (‖T‖ + 1)⁻¹ := mul_lt_mul_of_pos_left herr hpos
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact (not_lt_of_ge hle) ((mul_le_mul_of_nonneg_right (by linarith : ‖T‖ ≤ ‖T‖ + 1)
    (norm_nonneg _)).trans_lt hsmall)

private theorem spectrum_subset_essential (a : Symbol X k) :
    spectrumOf (k := k) (multiplication μ a) ⊆ measureEssentialRange μ a := by
  intro z hz
  by_contra h
  change ¬ (∀ e : ℝ, 0 < e → μ {x | ‖a.val x - z‖ ≤ e} ≠ 0) at h
  push Not at h
  obtain ⟨e, he, hnull⟩ := h
  let b : Symbol X k := plus (constant z) (scalar (-1) a)
  have hlarge : ∀ᵐ x ∂μ, e < ‖b.val x‖ := by
    have hlarge' : ∀ᵐ x ∂μ, e < ‖a.val x - z‖ := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hlarge'] with x hx
    change e < ‖z + (-1 : k) * a.val x‖
    simpa only [neg_one_mul, ← sub_eq_add_neg, norm_sub_rev z (a.val x)] using hx
  have hne : ∀ᵐ x ∂μ, b.val x ≠ 0 := hlarge.mono fun _ hx =>
    norm_pos_iff.mp (he.trans hx)
  have hbound : ∀ᵐ x ∂μ, ‖(reciprocal b).val x‖ ≤ e⁻¹ := by
    filter_upwards [hlarge] with x hx
    change ‖(b.val x)⁻¹‖ ≤ e⁻¹
    rw [norm_inv]
    exact inv_anti₀ he hx.le
  obtain ⟨T, hT, _⟩ := bounded_mul_graph (inv_nonneg.mpr he.le) hbound
  apply hz
  exact ⟨T, (congrArg inverse (shift_mul z a)).trans ((inverse_mul hne).trans hT)⟩

private theorem resolvent_mul (hμ : Semifinite μ) (a : Symbol X k) {z : k}
    (hz : z ∈ resolventSet (k := k) (multiplication μ a)) :
    inverse (resolventShift z (multiplication μ a)) =
      multiplication μ (reciprocal (plus (constant z) (scalar (-1) a))) := by
  obtain ⟨T, hT⟩ := hz
  rw [shift_mul] at hT ⊢
  let b : Symbol X k := plus (constant z) (scalar (-1) a)
  have hall (f : L²) : (T f, f) ∈ multiplication μ b := by
    change (f, T f) ∈ inverse (multiplication μ b)
    rw [hT]
    rfl
  apply inverse_mul
  apply ae_iff.mpr
  simp only [not_not]
  by_contra hne
  have hm : MeasurableSet {x | b.val x = 0} := measurableSet_eq_fun b.property measurable_const
  obtain ⟨t, hts, ht, htp, htf⟩ := finite_subset hμ hm hne
  let f : L² := indicatorConstLp 2 ht htf (1 : k)
  apply indicator_nonzero (k := k) ht htf htp
  change f = 0
  apply Lp.ext
  filter_upwards [mul_mem.mp (hall f), Lp.coeFn_zero k 2 μ,
    indicatorConstLp_coeFn_notMem (p := 2) (hs := ht) (hμs := htf) (c := (1 : k))]
    with x hfx hz' hn
  change (0 : L²) x = 0 at hz'
  change x ∉ t → f x = 0 at hn
  by_cases hx : x ∈ t
  · have hb : b.val x = 0 := hts hx
    rw [hfx, hb, zero_mul, hz']
  · exact (hn hx).trans hz'.symm

private theorem mul_inner_eq {a : Symbol X k} {f g u v : L²}
    (hfg : (f, g) ∈ multiplication μ a) (huv : (u, v) ∈ multiplication μ (starSymbol a)) :
    inner k f v = inner k g u := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mul_mem.mp hfg, mul_mem.mp huv] with x hg hv
  change v x = star (a.val x) * u x at hv
  rw [RCLike.inner_apply', RCLike.inner_apply', hg, hv, RCLike.star_def, map_mul]
  ring

private theorem regularizer_apply (a : Symbol X k) (x : X) :
    (regularizer a).val x = (((1 + ‖a.val x‖)⁻¹ : ℝ) : k) :=
  (RCLike.ofReal_inv _).symm

private theorem regularizer_nonzero (a : Symbol X k) (x : X) : (regularizer a).val x ≠ 0 := by
  rw [regularizer_apply]
  exact RCLike.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

private theorem regularizer_real (a : Symbol X k) : starSymbol (regularizer a) = regularizer a := by
  apply Subtype.ext
  funext x
  change star ((regularizer a).val x) = (regularizer a).val x
  simp [regularizer_apply, RCLike.star_def]

private theorem regularizing_maps (a : Symbol X k) :
    ∃ B C : L² →L[k] L², multiplication μ (regularizer a) = boundedGraph B ∧
      multiplication μ (times a (regularizer a)) = boundedGraph C := by
  have hb (x : X) : ‖(regularizer a).val x‖ = (1 + ‖a.val x‖)⁻¹ := by
    rw [regularizer_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  obtain ⟨B, hB, _⟩ := bounded_mul_graph (μ := μ) (a := regularizer a) (c := 1) zero_le_one
    (ae_of_all μ fun x => by rw [hb]; exact (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (norm_nonneg _)))
  have hCbound : ∀ x, ‖(times a (regularizer a)).val x‖ ≤ 1 := by
    intro x
    change ‖a.val x * (regularizer a).val x‖ ≤ 1
    rw [norm_mul, hb, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  obtain ⟨C, hC, _⟩ := bounded_mul_graph (μ := μ) (c := 1) zero_le_one (ae_of_all μ hCbound)
  exact ⟨B, C, hB, hC⟩

private theorem regularizer_graph (a : Symbol X k) {B : L² →L[k] L²}
    (hB : multiplication μ (regularizer a) = boundedGraph B) (f : L²) :
    ∀ᵐ x ∂μ, B f x = (regularizer a).val x * f x :=
  mul_mem.mp (show (f, B f) ∈ multiplication μ (regularizer a) by rw [hB]; rfl)

private theorem regularized_product_graph (a : Symbol X k) {C : L² →L[k] L²}
    (hC : multiplication μ (times a (regularizer a)) = boundedGraph C) (f : L²) :
    ∀ᵐ x ∂μ, C f x = a.val x * ((regularizer a).val x * f x) := by
  have hf : (f, C f) ∈ multiplication μ (times a (regularizer a)) := by rw [hC]; rfl
  filter_upwards [mul_mem.mp hf] with x hx
  simpa only [times, mul_assoc] using hx

private theorem mul_reg_pair (a : Symbol X k) {B C : L² →L[k] L²}
    (hB : multiplication μ (regularizer a) = boundedGraph B)
    (hC : multiplication μ (times a (regularizer a)) = boundedGraph C) (f : L²) :
    (B f, C f) ∈ multiplication μ a := by
  apply mul_mem.mpr
  filter_upwards [regularizer_graph a hB f, regularized_product_graph a hC f] with x hx hy
  rw [hx, hy]

private theorem regularizer_symmetric (a : Symbol X k) {B : L² →L[k] L²}
    (hB : multiplication μ (regularizer a) = boundedGraph B) (f g : L²) :
    inner k (B f) g = inner k f (B g) := by
  have hf : (f, B f) ∈ multiplication μ (regularizer a) := by rw [hB]; rfl
  have hg : (g, B g) ∈ multiplication μ (starSymbol (regularizer a)) := by
    rw [regularizer_real, hB]; rfl
  exact (mul_inner_eq hf hg).symm

private theorem mul_mem_iff_regularized (a : Symbol X k) {B C : L² →L[k] L²}
    (hB : multiplication μ (regularizer a) = boundedGraph B)
    (hC : multiplication μ (times a (regularizer a)) = boundedGraph C) (f g : L²) :
    (f, g) ∈ multiplication μ a ↔ B g = C f := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [regularizer_graph a hB g, regularized_product_graph a hC f, mul_mem.mp h]
      with x hx hy hxy
    rw [hx, hy, hxy, mul_left_comm]
  · intro h
    apply mul_mem.mpr
    filter_upwards [regularizer_graph a hB g, regularized_product_graph a hC f] with x hx hy
    apply mul_left_cancel₀ (regularizer_nonzero a x)
    rw [← hx, mul_left_comm, ← hy, h]

private theorem mul_graph_adjoint (a : Symbol X k) :
    graphAdjoint (k := k) (multiplication μ a) = multiplication μ (starSymbol a) := by
  apply Set.ext
  rintro ⟨f, g⟩
  refine ⟨?_, fun h u v huv => mul_inner_eq huv h⟩
  intro h
  obtain ⟨B, C, hB, hC⟩ := regularizing_maps (μ := μ) a
  have hs : multiplication μ (regularizer (starSymbol a)) = boundedGraph B := by
    have heq : regularizer (starSymbol a) = regularizer a := by
      apply Subtype.ext
      funext x
      rw [regularizer_apply, regularizer_apply]
      change (((1 + ‖star (a.val x)‖)⁻¹ : ℝ) : k) = (((1 + ‖a.val x‖)⁻¹ : ℝ) : k)
      rw [norm_star]
    rw [heq, hB]
  obtain ⟨_, D, _, hD⟩ := regularizing_maps (μ := μ) (starSymbol a)
  have heq (w : L²) : inner k w (B g) = inner k w (D f) := by
    calc
      inner k w (B g) = inner k (B w) g := (regularizer_symmetric a hB w g).symm
      _ = inner k (C w) f := h (B w) (C w) (mul_reg_pair a hB hC w)
      _ = inner k w (D f) := by
        rw [L2.inner_def, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [regularized_product_graph a hC w,
          regularized_product_graph (starSymbol a) hD f] with x hx hy
        change D f x = star (a.val x) * ((regularizer (starSymbol a)).val x * f x) at hy
        have hn : (regularizer (starSymbol a)).val x = star ((regularizer a).val x) := by
          rw [regularizer_apply, regularizer_apply]
          change (((1 + ‖star (a.val x)‖)⁻¹ : ℝ) : k) = star (((1 + ‖a.val x‖)⁻¹ : ℝ) : k)
          rw [norm_star]
          simp [RCLike.star_def]
        rw [RCLike.inner_apply', RCLike.inner_apply', hx, hy, hn, RCLike.star_def, map_mul, map_mul]
        ring
  apply (mul_mem_iff_regularized (starSymbol a) hs hD f g).mpr
  have hzero : B g - D f = 0 := (inner_self_eq_zero (𝕜 := k)).mp (by rw [inner_sub_right, heq, sub_self])
  exact sub_eq_zero.mp hzero

private theorem mul_closed (a : Symbol X k) : ClosedOperator (k := k) (multiplication μ a) := by
  refine ⟨inferInstance, ?_, graph_mul_zero a, ?_, ?_, ?_⟩
  · obtain ⟨B, C, hB, hC⟩ := regularizing_maps (μ := μ) a
    have heq : multiplication μ a = {p : L² × L² | B p.2 = C p.1} := by
      apply Set.ext
      rintro ⟨f, g⟩
      exact mul_mem_iff_regularized a hB hC f g
    rw [heq]
    exact isClosed_eq (B.continuous.comp continuous_snd) (C.continuous.comp continuous_fst)
  · intro x y u v hxy huv
    exact graph_mul_add hxy huv
  · intro c x y hxy
    exact mul_smul c hxy
  · intro x y z hxy hxz
    exact mul_output_unique hxy hxz

private theorem mul_dense (a : Symbol X k) : Dense (graphDomain (multiplication μ a)) := by
  obtain ⟨B, C, hB, hC⟩ := regularizing_maps (μ := μ) a
  let V : Submodule k L² := LinearMap.range B.toLinearMap
  have hV : Vᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro g hg
    have hall (f : L²) : inner k (B f) g = 0 :=
      (V.mem_orthogonal g).mp hg (B f) ⟨f, rfl⟩
    have hBg : B g = 0 := (inner_self_eq_zero (𝕜 := k)).mp (by
      rw [← regularizer_symmetric a hB, hall])
    apply Lp.ext
    filter_upwards [regularizer_graph a hB g, Lp.coeFn_zero k 2 μ] with x hx hx0
    rw [hBg] at hx
    change (0 : L²) x = 0 at hx0
    change g x = (0 : L²) x
    exact (mul_eq_zero.mp (hx.symm.trans hx0)).resolve_left (regularizer_nonzero a x) |>.trans hx0.symm
  have hdense : Dense (V : Set L²) := by
    have htop := V.orthogonal_orthogonal_eq_closure
    rw [hV, Submodule.bot_orthogonal_eq_top] at htop
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, ← htop]
    rfl
  apply hdense.mono
  rintro _ ⟨f, rfl⟩
  exact ⟨C f, mul_reg_pair a hB hC f⟩

private theorem mul_symmetric_selfAdjoint (hμ : Semifinite μ) (a : Symbol X k) :
    (Symmetric (k := k) (multiplication μ a) ↔ SelfAdjoint (k := k) (multiplication μ a)) ∧
    (SelfAdjoint (k := k) (multiplication μ a) ↔ ∀ᵐ x ∂μ, star (a.val x) = a.val x) := by
  have hreal (hs : ∀ᵐ x ∂μ, star (a.val x) = a.val x) :
      SelfAdjoint (k := k) (multiplication μ a) :=
    ⟨mul_closed a, mul_dense a, (mul_graph_adjoint a).trans (mul_ae_congr hs)⟩
  constructor
  · constructor
    · intro h
      change multiplication μ a ⊆ graphAdjoint (k := k) (multiplication μ a) at h
      rw [mul_graph_adjoint] at h
      exact hreal (eventuallyEq_comm.mp (graph_inclusion_ae hμ h))
    · intro h
      change multiplication μ a ⊆ graphAdjoint (k := k) (multiplication μ a)
      rw [h.2.2]
  · refine ⟨fun h => ?_, hreal⟩
    exact graph_inclusion_ae hμ ((mul_graph_adjoint a).symm.trans h.2.2).subset

end QAlgorithms.Papers.Independent.Claimed50.P05

open QAlgorithms.Papers.Independent.Claimed50.P05 hiding Symbol

variable {k : Type*} [RCLike k]
variable {X : Type*} [MeasurableSpace X]

/-- Corollary 4.6 in Haase, *The Functional Calculus Approach to the Spectral Theorem*. -/
theorem solution (mu : Measure X) (hmu : Semifinite mu)
    (a : QAlgorithms.Papers.Independent.Claimed50.P05.Symbol X k) :
    ((InjectiveOperator (multiplication mu a) ↔ mu {x | a.val x = 0} = 0) ∧
      (InjectiveOperator (multiplication mu a) → inverse (multiplication mu a) = multiplication mu (reciprocal a))) ∧
    ((BoundedOperator (k := k) (multiplication mu a) ↔ EssentiallyBounded mu a) ∧
      (∀ T : Lp k 2 mu →L[k] Lp k 2 mu, multiplication mu a = boundedGraph T →
        ENNReal.ofReal ‖T‖ = essentialNorm mu a)) ∧
    (spectrumOf (k := k) (multiplication mu a) = approximateSpectrum (k := k) (multiplication mu a) ∧
      approximateSpectrum (k := k) (multiplication mu a) = measureEssentialRange mu a) ∧
    (∀ z, z ∈ resolventSet (k := k) (multiplication mu a) →
      inverse (resolventShift z (multiplication mu a)) = multiplication mu (reciprocal (plus (constant z) (scalar (-1) a)))) ∧
    (∀ b : QAlgorithms.Papers.Independent.Claimed50.P05.Symbol X k,
      multiplication mu a = multiplication mu b → ∀ᵐ x ∂mu, a.val x = b.val x) ∧
    ((Symmetric (k := k) (multiplication mu a) ↔ SelfAdjoint (k := k) (multiplication mu a)) ∧
      (SelfAdjoint (k := k) (multiplication mu a) ↔ ∀ᵐ x ∂mu, star (a.val x) = a.val x)) := by
  have hi := injective_mul_iff hmu a
  have h₁ := spectrum_subset_essential (μ := mu) a
  have h₂ := fun z hz => in_approx_of_essential (a := a) hmu (z := z) hz
  have h₃ := approx_subset_spectrum (μ := mu) a
  refine ⟨⟨hi, fun h => inverse_mul (ae_iff.mpr (by simpa using hi.mp h))⟩,
    ⟨mul_bounded_iff hmu a, mul_opNorm hmu a⟩,
    ⟨Subset.antisymm (fun z hz => h₂ z (h₁ hz)) h₃,
      Subset.antisymm (fun _ hz => h₁ (h₃ hz)) h₂⟩,
    fun _ => resolvent_mul hmu a,
    fun _ h => graph_inclusion_ae hmu h.subset, mul_symmetric_selfAdjoint hmu a⟩

end
