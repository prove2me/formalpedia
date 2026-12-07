-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.cadlagSkeleton_borel
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:41:00.343176+00:00
-- url     : https://prove2.me/submissions/5c68ce60-2cd1-434f-b03a-daf63827c6cc

import Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# S-Borel leaf (Ch10 Build 6, Phase 1 Leaf 1) — WORKING DRAFT (local only)

Target: `Kyprianou.Ch10.Draft.cadlagSkeleton_borel`:
  `(∀ a, tcTriplePrime a ↔ cadlagSkeleton a) ∧ MeasurableSet {a | cadlagSkeleton a}`.

Route: TC''' (two-cluster VERDICT.md §6–§9). Structure:
  §1  φ-transform API (`massDist x y = |φ x - φ y|`, φ : Mass → Icc 0 1 homeo).
  §2  Borel bookkeeping: `{a | tcTriplePrime a}` is measurable (countable
      Boolean combination of open cylinders; tcA re-encoded over `List ℚ≥0`
      so the partition existential is countable).
  §3  Lemma 1 (rational limits ↔ cadlag extension).
  §4  TC''' ⇒ S (§7 threshold argument, in φ-coordinates, via Cauchy filters).
  §5  S ⇒ TC''' (§8 regulated-partition lemma + rational approximation).
  §6  Assembly.

STATUS: full proof written (0 sorries in code); round 2 server verdict was CE
(151 error chunks, all addressed in this revision); round 3 submission pending.
See RUN_LOG.md.

NOTE (2026-12-07): `List.Sorted` (binary-relation version) does NOT exist in
Lean v4.33.1 / Mathlib 0df444a (verified by #check probe + grep: the API is now
`List.SortedLT` etc.). The §2b list encoding below uses `List.SortedLT`
(`StrictMono l.get`), which is exactly what the tcA ↔ tcAList conversion needs.
-/

set_option autoImplicit false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10.Draft

namespace Kyprianou.Ch10.Draft

/-- §1. The φ-transform: `Mass → ℝ`, `φ ⊤ = 1`, `φ x = x/(1+x)` otherwise. -/
noncomputable def phi (x : Kyprianou.Ch10.Mass) : ℝ :=
  if x = ⊤ then 1 else x.toReal / (1 + x.toReal)

theorem massDist_eq_phi (x y : Kyprianou.Ch10.Mass) :
    massDist x y = |phi x - phi y| := rfl

/-- φ is measurable (singleton {⊤} + `ENNReal.toReal` measurability). -/
theorem measurable_phi : Measurable phi := by
  show Measurable fun x : Kyprianou.Ch10.Mass =>
    if x = ⊤ then (1 : ℝ) else x.toReal / (1 + x.toReal)
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_singleton ⊤
  · exact measurable_const
  · exact ENNReal.measurable_toReal.div
      (measurable_const.add ENNReal.measurable_toReal)

/-- The coordinate-difference map is measurable. -/
theorem measurable_massDist_apply (q q' : ℚ≥0) :
    Measurable (fun a : ℚ≥0 → Kyprianou.Ch10.Mass => massDist (a q) (a q')) := by
  have hsub : Measurable (fun a : ℚ≥0 → Kyprianou.Ch10.Mass =>
      phi (a q) - phi (a q')) :=
    (measurable_phi.comp (measurable_pi_apply q)).sub
      (measurable_phi.comp (measurable_pi_apply q'))
  exact continuous_abs.measurable.comp hsub

/-! ### §1b. φ/ψ API: φ is a strict order-embedding of Mass onto [0,1]. -/

theorem phi_nonneg (x : Kyprianou.Ch10.Mass) : 0 ≤ phi x := by
  unfold phi
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [if_neg hx]
    exact div_nonneg ENNReal.toReal_nonneg
      (add_nonneg zero_le_one ENNReal.toReal_nonneg)

theorem phi_top : phi (⊤ : Kyprianou.Ch10.Mass) = 1 := rfl

theorem phi_zero : phi (0 : Kyprianou.Ch10.Mass) = 0 := by simp [phi]

theorem phi_lt_one_of_ne_top {x : Kyprianou.Ch10.Mass} (hx : x ≠ ⊤) :
    phi x < 1 := by
  unfold phi
  rw [if_neg hx, div_lt_one (by
    have h : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    linarith)]
  have h : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  linarith

theorem phi_mem_Icc (x : Kyprianou.Ch10.Mass) : phi x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact phi_nonneg x
  · by_cases hx : x = ⊤
    · subst hx; exact le_of_eq phi_top
    · exact le_of_lt (phi_lt_one_of_ne_top hx)

theorem phi_strictMono : StrictMono phi := by
  intro x y hxy
  have hx : x ≠ ⊤ := lt_top_iff_ne_top.mp (lt_of_lt_of_le hxy le_top)
  by_cases hy : y = ⊤
  · subst hy; rw [phi_top]; exact phi_lt_one_of_ne_top hx
  · have hlt : x.toReal < y.toReal := (ENNReal.toReal_lt_toReal hx hy).mpr hxy
    have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
    have e : ∀ t : ℝ, 0 ≤ t → t / (1 + t) = 1 - 1 / (1 + t) := by
      intro t ht
      have h1t : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    unfold phi
    rw [if_neg hx, if_neg hy, e _ hx0, e _ hy0]
    have h1 : (0 : ℝ) < 1 + x.toReal := by linarith
    have h2 : (0 : ℝ) < 1 + y.toReal := by linarith
    have hdiv : (1 : ℝ) / (1 + y.toReal) < 1 / (1 + x.toReal) :=
      one_div_lt_one_div_of_lt h1 (by linarith)
    linarith

theorem phi_injective : Function.Injective phi := phi_strictMono.injective

/-- The inverse of φ, defined on all of ℝ by clamping to [0,1]. -/
noncomputable def psi (L : ℝ) : Kyprianou.Ch10.Mass :=
  if L ≤ 0 then 0 else if 1 ≤ L then ⊤ else ENNReal.ofReal (L / (1 - L))

theorem phi_psi_clamp (L : ℝ) : phi (psi L) = max 0 (min 1 L) := by
  unfold psi
  by_cases h0 : L ≤ 0
  · rw [if_pos h0, phi_zero, min_eq_right (by linarith : L ≤ 1), max_eq_left h0]
  · rw [if_neg h0]
    by_cases h1 : 1 ≤ L
    · rw [if_pos h1, phi_top, min_eq_left h1,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    · rw [if_neg h1]
      have hpos : 0 ≤ L / (1 - L) :=
        div_nonneg (le_of_lt (lt_of_not_ge h0)) (by linarith)
      have hne : ENNReal.ofReal (L / (1 - L)) ≠ ⊤ := ENNReal.ofReal_ne_top
      unfold phi
      rw [if_neg hne, ENNReal.toReal_ofReal hpos]
      have e : L / (1 - L) / (1 + L / (1 - L)) = L := by
        have h1L : (1 : ℝ) - L ≠ 0 := by linarith
        field_simp
        ring
      rw [e, min_eq_right (le_of_lt (lt_of_not_ge h1)),
        max_eq_right (le_of_lt (lt_of_not_ge h0))]

theorem phi_psi {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) : phi (psi L) = L := by
  rw [phi_psi_clamp, min_eq_right h1, max_eq_right h0]

theorem psi_phi (x : Kyprianou.Ch10.Mass) : psi (phi x) = x := by
  by_cases hx : x = ⊤
  · subst hx; rw [phi_top]
    unfold psi
    rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0), if_pos le_rfl]
  · by_cases hx0 : x = 0
    · subst hx0; rw [phi_zero]
      unfold psi; rw [if_pos le_rfl]
    · have hpos : 0 < phi x := by
        unfold phi; rw [if_neg hx]
        exact div_pos (ENNReal.toReal_pos hx0 hx) (by
          have h : 0 ≤ x.toReal := ENNReal.toReal_nonneg
          linarith)
      have hlt : phi x < 1 := phi_lt_one_of_ne_top hx
      unfold psi
      rw [if_neg (by linarith : ¬ phi x ≤ 0), if_neg (by linarith : ¬ 1 ≤ phi x)]
      have e : phi x / (1 - phi x) = x.toReal := by
        have hx0r : 0 ≤ x.toReal := ENNReal.toReal_nonneg
        rw [show phi x = x.toReal / (1 + x.toReal) from by
          unfold phi; rw [if_neg hx]]
        have h1 : (1 : ℝ) + x.toReal ≠ 0 := by linarith
        have h2 : (1 : ℝ) - x.toReal / (1 + x.toReal) ≠ 0 := by
          have he : (1 : ℝ) - x.toReal / (1 + x.toReal) = 1 / (1 + x.toReal) := by
            field_simp
            ring
          rw [he]
          exact one_div_pos.mpr (by linarith) |>.ne'
        field_simp
        ring
      rw [e, ENNReal.ofReal_toReal hx]

theorem massDist_nonneg (x y : Kyprianou.Ch10.Mass) : 0 ≤ massDist x y :=
  abs_nonneg _

theorem massDist_comm (x y : Kyprianou.Ch10.Mass) :
    massDist x y = massDist y x := by
  simp [massDist_eq_phi, abs_sub_comm]

theorem massDist_triangle (x y z : Kyprianou.Ch10.Mass) :
    massDist x z ≤ massDist x y + massDist y z := by
  rw [massDist_eq_phi, massDist_eq_phi, massDist_eq_phi]
  calc |phi x - phi z| = |(phi x - phi y) + (phi y - phi z)| := by
        congr 1; ring
    _ ≤ |phi x - phi y| + |phi y - phi z| := abs_add_le _ _

theorem massDist_eq_zero {x y : Kyprianou.Ch10.Mass} :
    massDist x y = 0 ↔ x = y := by
  rw [massDist_eq_phi, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h; exact phi_injective h
  · intro h; rw [h]

/-- `massDist` bounds are interval bounds in φ-coordinates (for `η ≥ 0`). -/
theorem massDist_le_iff {x y : Kyprianou.Ch10.Mass} {η : ℝ} (hη : 0 ≤ η) :
    massDist x y ≤ η ↔ psi (phi x - η) ≤ y ∧ y ≤ psi (phi x + η) := by
  have hx1 : phi x ≤ 1 := (phi_mem_Icc x).2
  have hy0 : 0 ≤ phi y := phi_nonneg y
  have hy1 : phi y ≤ 1 := (phi_mem_Icc y).2
  have hx0 : 0 ≤ phi x := phi_nonneg x
  have hclamp1 : phi (psi (phi x - η)) = max 0 (phi x - η) := by
    rw [phi_psi_clamp, min_eq_right (by linarith : phi x - η ≤ 1)]
  have hclamp2 : phi (psi (phi x + η)) = min 1 (phi x + η) := by
    rw [phi_psi_clamp, max_eq_right (le_min (by norm_num) (by linarith))]
  rw [massDist_eq_phi, abs_le]
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · rw [← phi_strictMono.le_iff_le]
      rw [hclamp1]
      exact max_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [← phi_strictMono.le_iff_le]
      rw [hclamp2]
      exact le_min hy1 (by linarith)
  · intro ⟨h1, h2⟩
    have h1' : max 0 (phi x - η) ≤ phi y := by
      have := phi_strictMono.monotone h1
      rwa [hclamp1] at this
    have h2' : phi y ≤ min 1 (phi x + η) := by
      have := phi_strictMono.monotone h2
      rwa [hclamp2] at this
    have h1'' : phi x - η ≤ phi y := le_trans (le_max_right _ _) h1'
    have h2'' : phi y ≤ phi x + η := le_trans h2' (min_le_right _ _)
    constructor <;> linarith

/-- `toReal` of a rational mass: the `ℚ≥0`-coercion to `Mass` factors through `ℝ≥0`. -/
lemma nnrat_toReal (q : ℚ≥0) : (((q : Kyprianou.Ch10.Mass)).toReal) = (q : ℝ) := by
  simp only [← ENNReal.coe_nnratCast, ENNReal.coe_toReal, NNRat.cast_def, NNReal.coe_div,
    NNReal.coe_natCast]

/-- ℚ≥0 is dense in Mass under `massDist`. -/

theorem exists_rat_massDist_lt (y : Kyprianou.Ch10.Mass) {η : ℝ} (hη : 0 < η) :
    ∃ v : ℚ≥0, massDist (v : Kyprianou.Ch10.Mass) y < η := by
  have hL0 : 0 ≤ phi y := phi_nonneg y
  have hL1 : phi y ≤ 1 := (phi_mem_Icc y).2
  by_cases hLtop : phi y = 1
  · have hy : y = ⊤ := by
      by_contra hne
      exact absurd hLtop (ne_of_lt (phi_lt_one_of_ne_top hne))
    subst hy
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    refine ⟨(n : ℚ≥0), ?_⟩
    have hne : (((n : ℚ≥0) : Kyprianou.Ch10.Mass)) ≠ ⊤ := ENNReal.coe_ne_top
    have htr : ((((n : ℚ≥0) : Kyprianou.Ch10.Mass)).toReal) = (n : ℝ) := by
      rw [nnrat_toReal]
      norm_cast
    have hphi : phi (((n : ℚ≥0) : Kyprianou.Ch10.Mass)) = (n : ℝ) / (1 + (n : ℝ)) := by
      unfold phi; rw [if_neg hne, htr]
    rw [massDist_eq_phi, phi_top, hphi]
    have h1 : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have e : |(n : ℝ) / (1 + (n : ℝ)) - 1| = 1 / (1 + (n : ℝ)) := by
      rw [abs_of_nonpos (by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hle : (n : ℝ) / (1 + (n : ℝ)) ≤ 1 := (div_le_one h1).mpr (by linarith)
        linarith)]
      field_simp
      ring
    rw [e, div_lt_iff₀ h1]
    have hn2 : (1 : ℝ) < (n : ℝ) * η := by
      rwa [div_lt_iff₀ hη] at hn
    nlinarith [hn2, hη]
  · have hL1' : phi y < 1 := lt_of_le_of_ne hL1 hLtop
    set T := phi y / (1 - phi y) with hT
    have hT0 : 0 ≤ T := div_nonneg hL0 (by linarith)
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, max 0 (T - η) < (r : ℝ) ∧ (r : ℝ) < T + η :=
      exists_rat_btwn (max_lt_iff.mpr ⟨by linarith, by linarith⟩)
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left 0 (T - η)) hr1)
    have hr0q : 0 ≤ r := by exact_mod_cast hr0
    have hclose : |(r : ℝ) - T| < η := by
      rw [abs_lt]
      constructor
      · have := lt_of_le_of_lt (le_max_right 0 (T - η)) hr1
        linarith
      · linarith
    set v : ℚ≥0 := ⟨r, hr0q⟩ with hvdef
    refine ⟨v, ?_⟩
    have hne : ((v : Kyprianou.Ch10.Mass)) ≠ ⊤ := by
      rw [← ENNReal.coe_nnratCast]
      exact ENNReal.coe_ne_top
    have htr : (((v : Kyprianou.Ch10.Mass)).toReal) = (r : ℝ) := by
      rw [nnrat_toReal]
      simp [hvdef]
    have hphi : phi ((v : Kyprianou.Ch10.Mass))
        = (r : ℝ) / (1 + (r : ℝ)) := by
      unfold phi; rw [if_neg hne, htr]
    have hLip : |(r : ℝ) / (1 + (r : ℝ)) - phi y| ≤ |(r : ℝ) - T| := by
      have h1 : (0 : ℝ) < 1 + (r : ℝ) := by linarith
      have h2 : (0 : ℝ) < 1 + T := by linarith
      have e : (r : ℝ) / (1 + (r : ℝ)) - T / (1 + T)
          = ((r : ℝ) - T) / ((1 + (r : ℝ)) * (1 + T)) := by
        field_simp; ring
      have hTphi : T / (1 + T) = phi y := by
        rw [hT]
        have h1L : (1 : ℝ) - phi y ≠ 0 := by linarith
        field_simp; ring
      rw [← hTphi, e, abs_div]
      have h3 : (1 : ℝ) ≤ (1 + (r : ℝ)) * (1 + T) := by
        have hr0' : (0 : ℝ) ≤ (r : ℝ) := hr0
        nlinarith [hr0', hT0]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + (r : ℝ)) * (1 + T))]
      exact div_le_self (abs_nonneg _) h3
    rw [massDist_eq_phi, hphi]
    exact lt_of_le_of_lt hLip hclose

/-- The coordinate-difference map against a constant centre is measurable. -/
theorem measurable_massDist_apply_const (q : ℚ≥0) (v : Kyprianou.Ch10.Mass) :
    Measurable (fun a : ℚ≥0 → Kyprianou.Ch10.Mass => massDist (a q) v) := by
  have hsub : Measurable (fun a : ℚ≥0 → Kyprianou.Ch10.Mass => phi (a q) - phi v) :=
    (measurable_phi.comp (measurable_pi_apply q)).sub measurable_const
  have h := continuous_abs.measurable.comp hsub
  simpa only [massDist_eq_phi, Function.comp_def] using h

/-- §2a. (C3) is measurable: countable ⋂ over q₀,k of countable ⋃ over δ
    of countable ⋂ over q of open cylinders. (Implications are discharged
    by case-splitting, so no Prop-indexed ⋂/⋃ is needed.) -/
theorem measurableSet_tcC3 : MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcC3 a} := by
  haveI : Countable ℚ≥0 := by
    show Countable {q : ℚ // 0 ≤ q}
    infer_instance
  show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
    ∀ (q₀ : ℚ≥0) (k : ℕ), 0 < k →
      ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
        massDist (a q) (a q₀) < 1 / (k : ℝ)}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro q₀
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro k
  by_cases hk : 0 < k
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        0 < k → ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
          massDist (a q) (a q₀) < 1 / (k : ℝ)} =
        {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
            massDist (a q) (a q₀) < 1 / (k : ℝ)} := by
      ext a; simp only [hk, true_implies]
    rw [e, Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro δ
    by_cases hδ : 0 < δ
    · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
            massDist (a q) (a q₀) < 1 / (k : ℝ)} =
          {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
              massDist (a q) (a q₀) < 1 / (k : ℝ)} := by
        ext a; simp only [hδ, true_and]
      rw [e, Set.ofPred_forall]
      apply MeasurableSet.iInter; intro q
      by_cases hq : q₀ < q
      · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            q₀ < q → q < q₀ + δ → massDist (a q) (a q₀) < 1 / (k : ℝ)} =
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
              q < q₀ + δ → massDist (a q) (a q₀) < 1 / (k : ℝ)} := by
          ext a; simp only [hq, true_implies]
        rw [e]
        by_cases hq' : q < q₀ + δ
        · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
              q < q₀ + δ → massDist (a q) (a q₀) < 1 / (k : ℝ)} =
              {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q) (a q₀) < 1 / (k : ℝ)} := by
            ext a; simp only [hq', true_implies]
          rw [e]
          exact (measurable_massDist_apply q q₀) measurableSet_Iio
        · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
              q < q₀ + δ → massDist (a q) (a q₀) < 1 / (k : ℝ)} = Set.univ := by
            ext a; simp [hq']
          rw [e]; exact MeasurableSet.univ
      · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            q₀ < q → q < q₀ + δ → massDist (a q) (a q₀) < 1 / (k : ℝ)} =
            Set.univ := by
          ext a; simp [hq]
        rw [e]; exact MeasurableSet.univ
    · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
            massDist (a q) (a q₀) < 1 / (k : ℝ)} = ∅ := by
        ext a; simp [hδ]
      rw [e]; exact MeasurableSet.empty
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        0 < k → ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
          massDist (a q) (a q₀) < 1 / (k : ℝ)} = Set.univ := by
      ext a; simp [hk]
    rw [e]; exact MeasurableSet.univ

/-- Helper: an implication with an `a`-independent hypothesis preserves
    measurability (the set is either the inner set or `univ`). -/
theorem measurableSet_imp_const {c : Prop} [Decidable c]
    {s : Set (ℚ≥0 → Kyprianou.Ch10.Mass)} (hs : MeasurableSet s) :
    MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | c → a ∈ s} := by
  by_cases hc : c
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass | c → a ∈ s} = s := by
      ext a; simp only [Set.mem_setOf_eq, hc, true_implies]
    rw [e]; exact hs
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass | c → a ∈ s} = Set.univ := by
      ext a; simp only [Set.mem_setOf_eq, hc, false_implies, Set.mem_univ]
    rw [e]; exact MeasurableSet.univ

/-- §2b. One two-cluster piece is measurable (countable Boolean combination
    of cylinders: (C1) is a countable ⋂ of finite ⋃s of cylinders, (C2) a
    countable ⋂ of complements of finite ⋂s of cylinders). -/
theorem measurableSet_twoClusterPiece (r : ℕ → ℚ≥0) (j : ℕ) (v₁ v₂ : ℚ≥0)
    (ε : ℝ) :
    MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
      twoClusterPiece a r j v₁ v₂ ε} := by
  haveI : Countable ℚ≥0 := by
    show Countable {q : ℚ // 0 ≤ q}
    infer_instance
  show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
    (∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
      massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε) ∧
    ((∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
        ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
            massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)) ∨
     (∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
        ¬ (massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε ∧
            massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q') (v₂ : Kyprianou.Ch10.Mass) ≥ ε)))}
  apply MeasurableSet.inter
  · -- (C1)
    show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
      ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
        massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
        massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter; intro q
    apply measurableSet_imp_const
    apply measurableSet_imp_const
    exact ((measurable_massDist_apply_const q (v₁ : Kyprianou.Ch10.Mass))
      measurableSet_Iio).union
      ((measurable_massDist_apply_const q (v₂ : Kyprianou.Ch10.Mass))
        measurableSet_Iio)
  · -- (C2): a disjunction of two countable no-alternation conditions.
    apply MeasurableSet.union
    · show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        ∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
          ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
              massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
              massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
              massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)}
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter; intro q
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter; intro q'
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
                massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
                massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
                massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)} =
          (({a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε} ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε}ᶜ ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε} ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε}ᶜ)ᶜ) := by
        ext a
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_lt, ge_iff_le,
          and_assoc]
      show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
            massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)}
      rw [e]
      apply MeasurableSet.compl
      apply MeasurableSet.inter
      · apply MeasurableSet.inter
        · apply MeasurableSet.inter
          · exact (measurable_massDist_apply_const q (v₁ : Kyprianou.Ch10.Mass))
              measurableSet_Iio
          · exact ((measurable_massDist_apply_const q (v₂ : Kyprianou.Ch10.Mass))
              measurableSet_Iio).compl
        · exact (measurable_massDist_apply_const q' (v₂ : Kyprianou.Ch10.Mass))
            measurableSet_Iio
      · exact ((measurable_massDist_apply_const q' (v₁ : Kyprianou.Ch10.Mass))
          measurableSet_Iio).compl
    · show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        ∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
          ¬ (massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
              massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε ∧
              massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε ∧
              massDist (a q') (v₂ : Kyprianou.Ch10.Mass) ≥ ε)}
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter; intro q
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter; intro q'
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      apply measurableSet_imp_const
      have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            ¬ (massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
                massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε ∧
                massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε ∧
                massDist (a q') (v₂ : Kyprianou.Ch10.Mass) ≥ ε)} =
          (({a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε} ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε}ᶜ ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε} ∩
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
                massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε}ᶜ)ᶜ) := by
        ext a
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_lt, ge_iff_le,
          and_assoc]
      show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        ¬ (massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε ∧
            massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε ∧
            massDist (a q') (v₂ : Kyprianou.Ch10.Mass) ≥ ε)}
      rw [e]
      apply MeasurableSet.compl
      apply MeasurableSet.inter
      · apply MeasurableSet.inter
        · apply MeasurableSet.inter
          · exact (measurable_massDist_apply_const q (v₂ : Kyprianou.Ch10.Mass))
              measurableSet_Iio
          · exact ((measurable_massDist_apply_const q (v₁ : Kyprianou.Ch10.Mass))
              measurableSet_Iio).compl
        · exact (measurable_massDist_apply_const q' (v₁ : Kyprianou.Ch10.Mass))
            measurableSet_Iio
      · exact ((measurable_massDist_apply_const q' (v₂ : Kyprianou.Ch10.Mass))
          measurableSet_Iio).compl

/-- The image of a strictly monotone-on-`[0,m]` rational function under
    `List.range (m+1)` is strictly sorted. -/
theorem sortedLT_map_range {r : ℕ → ℚ≥0} {m : ℕ}
    (hr : StrictMonoOn r (Set.Iic m)) :
    ((List.range (m + 1)).map r).SortedLT := by
  have hlen : (List.map r (List.range (m + 1))).length = m + 1 := by simp
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_map, List.getElem_map,
    List.getElem_range (by simp only [List.length_range]; omega),
    List.getElem_range (by simp only [List.length_range]; omega)]
  have hi' : i ≤ m := by
    simp only [List.length_map, List.length_range] at hi; omega
  have hj' : j ≤ m := by
    simp only [List.length_map, List.length_range] at hj; omega
  exact hr (Set.mem_Iic.mpr hi') (Set.mem_Iic.mpr hj') hij

/-- `getD` is strictly monotone on a strictly sorted list. -/
theorem getD_lt_of_sortedLT {l : List ℚ≥0} (h : l.SortedLT) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) : l.getD i 0 < l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (lt_trans hij hj), List.getD_eq_getElem _ _ hj]
  exact (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp h))
    i j (lt_trans hij hj) hj hij

/-- §2b. List-encoded (A): partitions as `List ℚ≥0` (countable), so the
    existential over partitions is a countable union.
    NOTE: `List.Sorted` does not exist in this Mathlib rev; `SortedLT`
    (`StrictMono l.get`) is used instead. -/
def tcAList (a : ℚ≥0 → Kyprianou.Ch10.Mass) : Prop :=
  ∀ (N k : ℕ), 0 < k →
    ∃ l : List ℚ≥0, l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧
      l.SortedLT ∧
      ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
        twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))

theorem tcA_iff_tcAList (a : ℚ≥0 → Kyprianou.Ch10.Mass) : tcA a ↔ tcAList a := by
  constructor
  · intro h N k hk
    obtain ⟨m, r, hr0, hrm, hmono, hpiece⟩ := h N k hk
    have hget : ∀ i : ℕ, i ≤ m →
        ((List.range (m + 1)).map r).getD i 0 = r i := by
      intro i hi
      rw [← hr0, List.getD_map]
      congr 1
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_range]; omega),
        List.getElem_range (by simp only [List.length_range]; omega)]
    refine ⟨(List.range (m + 1)).map r, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      have hlen : ((List.range (m + 1)).map r).length = m + 1 := by
        rw [List.length_map, List.length_range]
      rw [hnil, List.length_nil] at hlen
      omega
    · have h1 : ((List.range (m + 1)).map r).getLast? = some (r m) := by
        rw [List.getLast?_map, List.getLast?_range, if_neg (by omega : ¬ m + 1 = 0),
          show m + 1 - 1 = m from by omega]
        rfl
      rw [List.getLast!_eq_getLast?_getD, h1]
      exact hrm
    · rw [List.head!_eq_getElem!, List.getElem!_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (by omega : 0 < m + 1)]
      exact hr0
    · exact sortedLT_map_range hmono
    · intro j hj
      have hj' : j < m := by
        have hlen : ((List.range (m + 1)).map r).length = m + 1 := by
          rw [List.length_map, List.length_range]
        omega
      obtain ⟨v₁, v₂, hv⟩ := hpiece j hj'
      refine ⟨v₁, v₂, ?_⟩
      simp only [twoClusterPiece] at hv ⊢
      rw [hget j (by omega), hget (j + 1) (by omega)]
      exact hv
  · intro h N k hk
    obtain ⟨l, hlne, hllast, hlhead, hsort, hpiece⟩ := h N k hk
    have hpos : 0 < l.length := by
      cases hl : l with
      | nil => exact absurd hl hlne
      | cons a l => simp
    have h0 : l.getD 0 0 = l.head! := by
      cases l <;> rfl
    have hlast : l.getD (l.length - 1) 0 = l.getLast! := by
      have hlt : l.length - 1 < l.length := by omega
      rw [List.getLast!_eq_getElem!, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt, Option.getD_some]
    refine ⟨l.length - 1, fun i => l.getD i 0, ?_, ?_, ?_, ?_⟩
    · exact h0.trans hlhead
    · exact hlast.trans hllast
    · intro i hi j hj hij
      simp only [Set.mem_Iic] at hi hj
      exact getD_lt_of_sortedLT hsort hij (by omega : j < l.length)
    · intro j hj
      obtain ⟨v₁, v₂, hv⟩ := hpiece j (by omega : j + 1 < l.length)
      exact ⟨v₁, v₂, hv⟩

theorem measurableSet_tcA : MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcA a} := by
  haveI : Countable ℚ≥0 := by
    show Countable {q : ℚ // 0 ≤ q}
    infer_instance
  simp only [tcA_iff_tcAList]
  show MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass |
    ∀ (N k : ℕ), 0 < k → ∃ l : List ℚ≥0, l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧
      l.head! = 0 ∧ l.SortedLT ∧
      ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
        twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro N
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro k
  by_cases hk : 0 < k
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        0 < k → ∃ l : List ℚ≥0, l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧
          l.SortedLT ∧ ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
            twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} =
        {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          ∃ l : List ℚ≥0, l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧
            l.SortedLT ∧ ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} := by
      ext a; simp only [hk, true_implies]
    rw [e, Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro l
    by_cases hl : l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧ l.SortedLT
    · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧ l.SortedLT ∧
            ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} =
          {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} := by
        ext a
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨-, -, -, -, h⟩; exact h
        · intro h; exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, h⟩
      rw [e, Set.ofPred_forall]
      apply MeasurableSet.iInter; intro j
      by_cases hj : j + 1 < l.length
      · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} =
            {a : ℚ≥0 → Kyprianou.Ch10.Mass |
              ∃ v₁ v₂ : ℚ≥0,
                twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} := by
          ext a; simp only [hj, true_implies]
        rw [e, Set.ofPred_exists]
        apply MeasurableSet.iUnion; intro v₁
        rw [Set.ofPred_exists]
        apply MeasurableSet.iUnion; intro v₂
        exact measurableSet_twoClusterPiece _ _ _ _ _
      · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
            j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} =
            Set.univ := by
          ext a; simp [hj]
        rw [e]; exact MeasurableSet.univ
    · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
          l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧ l.SortedLT ∧
            ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
              twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} = ∅ := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3, h4, -⟩
        exact hl ⟨h1, h2, h3, h4⟩
      rw [e]; exact MeasurableSet.empty
  · have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass |
        0 < k → ∃ l : List ℚ≥0, l ≠ [] ∧ l.getLast! = (N : ℚ≥0) ∧ l.head! = 0 ∧
          l.SortedLT ∧ ∀ j : ℕ, j + 1 < l.length → ∃ v₁ v₂ : ℚ≥0,
            twoClusterPiece a (fun i => l.getD i 0) j v₁ v₂ (1 / (k : ℝ))} =
        Set.univ := by
      ext a; simp [hk]
    rw [e]; exact MeasurableSet.univ

theorem measurableSet_tcTriplePrime :
    MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcTriplePrime a} := by
  have e : {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcTriplePrime a} =
      {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcA a} ∩
      {a : ℚ≥0 → Kyprianou.Ch10.Mass | tcC3 a} := by
    ext a; simp [tcTriplePrime]
  rw [e]
  exact measurableSet_tcA.inter measurableSet_tcC3

/-- §3. Bridge: `Tendsto` in Mass ⇔ `massDist` ε–δ form, for any filter.
    The φ-coordinate bounds are the whole content; the filter is abstract. -/
theorem eventually_phi_bounds {f : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    {y : Kyprianou.Ch10.Mass} {l : Filter Kyprianou.Ch10.Time}
    (h : Tendsto f l (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, phi y - ε < phi (f s) ∧ phi (f s) < phi y + ε := by
  have hord := (tendsto_order.mp h)
  have hE1 : ∀ᶠ s in l, phi y - ε < phi (f s) := by
    by_cases h1 : phi y - ε / 2 ≤ 0
    · apply Filter.Eventually.of_forall
      intro s
      have hnn := phi_nonneg (f s)
      have hyy := phi_nonneg y
      linarith
    · have hlt : phi (psi (phi y - ε / 2)) < phi y := by
        rw [phi_psi (by linarith : 0 ≤ phi y - ε / 2)
          (by have := (phi_mem_Icc y).2; linarith : phi y - ε / 2 ≤ 1)]
        linarith
      have hlo : psi (phi y - ε / 2) < y := phi_strictMono.lt_iff_lt.mp hlt
      filter_upwards [hord.1 _ hlo] with s hs
      have h2 := phi_strictMono.lt_iff_lt.mpr hs
      rw [phi_psi (by linarith : 0 ≤ phi y - ε / 2)
        (by have := (phi_mem_Icc y).2; linarith : phi y - ε / 2 ≤ 1)] at h2
      linarith
  have hE2 : ∀ᶠ s in l, phi (f s) < phi y + ε := by
    by_cases h2 : 1 ≤ phi y + ε / 2
    · apply Filter.Eventually.of_forall
      intro s
      have h1 := (phi_mem_Icc (f s)).2
      have hyy := (phi_mem_Icc y).2
      linarith
    · have hlt : phi y < phi (psi (phi y + ε / 2)) := by
        rw [phi_psi (by have := phi_nonneg y; linarith : 0 ≤ phi y + ε / 2)
          (by linarith : phi y + ε / 2 ≤ 1)]
        linarith
      have hhi : y < psi (phi y + ε / 2) := phi_strictMono.lt_iff_lt.mp hlt
      filter_upwards [hord.2 _ hhi] with s hs
      have h3 := phi_strictMono.lt_iff_lt.mpr hs
      rw [phi_psi (by have := phi_nonneg y; linarith : 0 ≤ phi y + ε / 2)
        (by linarith : phi y + ε / 2 ≤ 1)] at h3
      linarith
  exact hE1.and hE2

/-- Right-sided bridge. -/
theorem tendsto_nhdsWithin_Ici_iff_massDist
    {f : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    {t : Kyprianou.Ch10.Time} {y : Kyprianou.Ch10.Mass} :
    Tendsto f (𝓝[Set.Ici t] t) (𝓝 y) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s : Kyprianou.Ch10.Time, (t : ℝ) ≤ (s : ℝ) →
          (s : ℝ) < (t : ℝ) + δ → massDist (f s) y < ε := by
  constructor
  · intro h ε hε
    have hE := eventually_phi_bounds h hε
    rw [eventually_nhdsWithin_iff] at hE
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hE
    refine ⟨δ, hδ, ?_⟩
    intro s hts hst
    have hmem : s ∈ Set.Ici t := NNReal.coe_le_coe.mp hts
    have hdist : dist s t < δ := by
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      rw [hd, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (s : ℝ) - (t : ℝ))]
      linarith
    have hP := hδ' hdist hmem
    rw [massDist_eq_phi, abs_lt]
    constructor <;> linarith [hP.1, hP.2]
  · intro h
    rw [tendsto_order]
    constructor
    · intro y' hy'
      have hε : (0 : ℝ) < phi y - phi y' := by
        have hlt := phi_strictMono.lt_iff_lt.mpr hy'
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := h (phi y - phi y') hε
      rw [eventually_nhdsWithin_iff]
      apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ)
      intro s hs hst
      have hdist : dist s t < δ := hs
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      have hts : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hst
      have hst2 : (s : ℝ) < (t : ℝ) + δ := by
        rw [hd, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (s : ℝ) - (t : ℝ))] at hdist
        linarith
      have hm := hδ' s hts hst2
      rw [massDist_eq_phi, abs_lt] at hm
      have hlt : phi y' < phi (f s) := by linarith [hm.1]
      exact phi_strictMono.lt_iff_lt.mp hlt
    · intro y' hy'
      have hε : (0 : ℝ) < phi y' - phi y := by
        have hlt := phi_strictMono.lt_iff_lt.mpr hy'
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := h (phi y' - phi y) hε
      rw [eventually_nhdsWithin_iff]
      apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ)
      intro s hs hst
      have hdist : dist s t < δ := hs
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      have hts : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hst
      have hst2 : (s : ℝ) < (t : ℝ) + δ := by
        rw [hd, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (s : ℝ) - (t : ℝ))] at hdist
        linarith
      have hm := hδ' s hts hst2
      rw [massDist_eq_phi, abs_lt] at hm
      have hlt : phi (f s) < phi y' := by linarith [hm.2]
      exact phi_strictMono.lt_iff_lt.mp hlt

/-- Left-sided bridge. -/
theorem tendsto_nhdsWithin_Iio_iff_massDist
    {f : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    {t : Kyprianou.Ch10.Time} {y : Kyprianou.Ch10.Mass} :
    Tendsto f (𝓝[Set.Iio t] t) (𝓝 y) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s : Kyprianou.Ch10.Time, (s : ℝ) < (t : ℝ) →
          (t : ℝ) - δ < (s : ℝ) → massDist (f s) y < ε := by
  constructor
  · intro h ε hε
    have hE := eventually_phi_bounds h hε
    rw [eventually_nhdsWithin_iff] at hE
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hE
    refine ⟨δ, hδ, ?_⟩
    intro s hts hst
    have hmem : s ∈ Set.Iio t := hts
    have hdist : dist s t < δ := by
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      rw [hd, abs_of_nonpos (by linarith : (s : ℝ) - (t : ℝ) ≤ 0)]
      linarith
    have hP := hδ' hdist hmem
    rw [massDist_eq_phi, abs_lt]
    constructor <;> linarith [hP.1, hP.2]
  · intro h
    rw [tendsto_order]
    constructor
    · intro y' hy'
      have hε : (0 : ℝ) < phi y - phi y' := by
        have hlt := phi_strictMono.lt_iff_lt.mpr hy'
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := h (phi y - phi y') hε
      rw [eventually_nhdsWithin_iff]
      apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ)
      intro s hs hst
      have hdist : dist s t < δ := hs
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      have hts : (s : ℝ) < (t : ℝ) := hst
      have hst2 : (t : ℝ) - δ < (s : ℝ) := by
        rw [hd, abs_of_nonpos (by linarith : (s : ℝ) - (t : ℝ) ≤ 0)] at hdist
        linarith
      have hm := hδ' s hts hst2
      rw [massDist_eq_phi, abs_lt] at hm
      have hlt : phi y' < phi (f s) := by linarith [hm.1]
      exact phi_strictMono.lt_iff_lt.mp hlt
    · intro y' hy'
      have hε : (0 : ℝ) < phi y' - phi y := by
        have hlt := phi_strictMono.lt_iff_lt.mpr hy'
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := h (phi y' - phi y) hε
      rw [eventually_nhdsWithin_iff]
      apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ)
      intro s hs hst
      have hdist : dist s t < δ := hs
      have hd : dist s t = |(s : ℝ) - (t : ℝ)| := Real.dist_eq _ _
      have hts : (s : ℝ) < (t : ℝ) := hst
      have hst2 : (t : ℝ) - δ < (s : ℝ) := by
        rw [hd, abs_of_nonpos (by linarith : (s : ℝ) - (t : ℝ) ≤ 0)] at hdist
        linarith
      have hm := hδ' s hts hst2
      rw [massDist_eq_phi, abs_lt] at hm
      have hlt : phi (f s) < phi y' := by linarith [hm.2]
      exact phi_strictMono.lt_iff_lt.mp hlt

/- §3. Lemma 1 (parent spike §3): rational right/left limits + agreement
    at rationals iff cadlag extension exists. -/
/-- ε–δ form of the rational right-limit at `t` (avoids filter/coercion
    subtleties between `ℚ≥0` and `ℝ≥0`; the bridge to `IsCadlag`'s
    `Tendsto` form goes through `tendsto_order` / `ContinuousWithinAt`). -/
def ratRightLim (a : ℚ≥0 → Kyprianou.Ch10.Mass) (t : Kyprianou.Ch10.Time)
    (R : Kyprianou.Ch10.Mass) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
    ∀ q : ℚ≥0, (t : ℝ) < (q : ℝ) → (q : ℝ) < (t : ℝ) + (δ : ℝ) →
      massDist (a q) R < ε

def ratLeftLim (a : ℚ≥0 → Kyprianou.Ch10.Mass) (t : Kyprianou.Ch10.Time)
    (L : Kyprianou.Ch10.Mass) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
    ∀ q : ℚ≥0, (q : ℝ) < (t : ℝ) → (t : ℝ) - (δ : ℝ) < (q : ℝ) →
      massDist (a q) L < ε

theorem lemma1 (a : ℚ≥0 → Kyprianou.Ch10.Mass) :
    cadlagSkeleton a ↔
      ∃ R : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass,
        (∀ t : Kyprianou.Ch10.Time, ratRightLim a t (R t)) ∧
        (∀ t : Kyprianou.Ch10.Time, 0 < t →
          ∃ L : Kyprianou.Ch10.Mass, ratLeftLim a t L) ∧
        (∀ q : ℚ≥0, a q = R q) := by
  constructor
  · rintro ⟨g, hg, hga⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t
      have hcont : Tendsto g (𝓝[Set.Ici t] t) (𝓝 (g t)) := (hg t).1
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := (tendsto_nhdsWithin_Ici_iff_massDist.mp hcont) ε hε
      obtain ⟨δq, hδq1, hδq2⟩ : ∃ δq : ℚ, 0 < (δq : ℝ) ∧ (δq : ℝ) < δ :=
        exists_rat_btwn (by linarith : (0 : ℝ) < δ)
      refine ⟨δq, by exact_mod_cast hδq1, ?_⟩
      intro q hq1 hq2
      have hcoe : ((q : Kyprianou.Ch10.Time) : ℝ) = (q : ℝ) := by norm_cast
      have h1 : (t : ℝ) ≤ ((q : Kyprianou.Ch10.Time) : ℝ) := by
        rw [hcoe]; exact le_of_lt hq1
      have h2 : ((q : Kyprianou.Ch10.Time) : ℝ) < (t : ℝ) + δ := by
        rw [hcoe]; linarith [hq2, hδq2]
      have hm := hδ' (q : Kyprianou.Ch10.Time) h1 h2
      rwa [hga q] at hm
    · intro t ht
      obtain ⟨L, hL⟩ := (hg t).2
      refine ⟨L, ?_⟩
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := (tendsto_nhdsWithin_Iio_iff_massDist.mp hL) ε hε
      obtain ⟨δq, hδq1, hδq2⟩ : ∃ δq : ℚ, 0 < (δq : ℝ) ∧ (δq : ℝ) < δ :=
        exists_rat_btwn (by linarith : (0 : ℝ) < δ)
      refine ⟨δq, by exact_mod_cast hδq1, ?_⟩
      intro q hq1 hq2
      have hcoe : ((q : Kyprianou.Ch10.Time) : ℝ) = (q : ℝ) := by norm_cast
      have h1 : ((q : Kyprianou.Ch10.Time) : ℝ) < (t : ℝ) := by
        rw [hcoe]; exact hq1
      have h2 : (t : ℝ) - δ < ((q : Kyprianou.Ch10.Time) : ℝ) := by
        rw [hcoe]; linarith [hq2, hδq2]
      have hm := hδ' (q : Kyprianou.Ch10.Time) h1 h2
      rwa [hga q] at hm
    · intro q; exact (hga q).symm
  · rintro ⟨R, hR, hL, hagree⟩
    refine ⟨R, ?_, ?_⟩
    · intro t
      constructor
      · -- `R` is right-continuous at `t`: bridge (←) from `ratRightLim`.
        show Tendsto R (𝓝[Set.Ici t] t) (𝓝 (R t))
        rw [tendsto_nhdsWithin_Ici_iff_massDist]
        intro ε hε
        obtain ⟨δq, hδq, hδq'⟩ := hR t (ε / 2) (by linarith)
        refine ⟨(δq : ℝ), by exact_mod_cast hδq, ?_⟩
        intro s hts hst
        by_cases hst0 : s = t
        · subst hst0
          rw [massDist_eq_phi]
          simp [hε]
        · have hts' : (t : ℝ) < (s : ℝ) := by
            apply lt_of_le_of_ne hts
            intro hcon
            apply hst0
            exact_mod_cast hcon.symm
          obtain ⟨δs, hδs, hδs'⟩ := hR s (ε / 2) (by linarith)
          obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, (s : ℝ) < (r : ℝ) ∧
              (r : ℝ) < min ((s : ℝ) + (δs : ℝ)) ((t : ℝ) + (δq : ℝ)) :=
            exists_rat_btwn (by
              apply lt_min
              · have hδs' : (0 : ℝ) < (δs : ℝ) := by exact_mod_cast hδs
                linarith
              · exact hst)
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := by
            have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
            linarith
          set q : ℚ≥0 := ⟨r, by exact_mod_cast hr0⟩ with hqdef
          have hqr : ((q : ℚ≥0) : ℝ) = (r : ℝ) := rfl
          have hq1 : (t : ℝ) < (q : ℝ) := by rw [hqr]; linarith [hr1, hts']
          have hq2 : (q : ℝ) < (t : ℝ) + (δq : ℝ) := by
            rw [hqr]; exact lt_of_lt_of_le hr2 (min_le_right _ _)
          have hq3 : (s : ℝ) < (q : ℝ) := by rw [hqr]; exact hr1
          have hq4 : (q : ℝ) < (s : ℝ) + (δs : ℝ) := by
            rw [hqr]; exact lt_of_lt_of_le hr2 (min_le_left _ _)
          have hm1 := hδq' q hq1 hq2
          have hm2 := hδs' q hq3 hq4
          rw [hagree q] at hm1 hm2
          calc massDist (R s) (R t)
              ≤ massDist (R s) (R q) + massDist (R q) (R t) :=
                massDist_triangle _ _ _
            _ < ε / 2 + ε / 2 := by
                have h1 : massDist (R s) (R q) < ε / 2 := by
                  rw [massDist_comm]; exact hm2
                exact add_lt_add h1 hm1
            _ = ε := by ring
      · -- `R` has a left limit at `t` (vacuous at `t = 0`, bridge (←) else).
        by_cases ht0 : t = 0
        · subst ht0
          refine ⟨0, ?_⟩
          have hIio : Set.Iio (0 : Kyprianou.Ch10.Time) = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            intro y hy
            exact (not_lt_of_ge (by positivity : (0 : Kyprianou.Ch10.Time) ≤ y)) hy
          rw [hIio, nhdsWithin_empty]
          exact tendsto_bot
        · have ht : 0 < t :=
            lt_of_le_of_ne (by positivity : (0 : Kyprianou.Ch10.Time) ≤ t) (Ne.symm ht0)
          obtain ⟨L, hLL⟩ := hL t ht
          refine ⟨L, ?_⟩
          rw [tendsto_nhdsWithin_Iio_iff_massDist]
          intro ε hε
          obtain ⟨δq, hδq, hδq'⟩ := hLL (ε / 2) (by linarith)
          refine ⟨(δq : ℝ), by exact_mod_cast hδq, ?_⟩
          intro s hts hst
          obtain ⟨δs, hδs, hδs'⟩ := hR s (ε / 2) (by linarith)
          obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ,
              max (s : ℝ) ((t : ℝ) - (δq : ℝ)) < (r : ℝ) ∧
              (r : ℝ) < min ((s : ℝ) + (δs : ℝ)) (t : ℝ) :=
            exists_rat_btwn (by
              apply lt_min
              · apply max_lt_iff.mpr
                constructor
                · have hδs' : (0 : ℝ) < (δs : ℝ) := by exact_mod_cast hδs
                  linarith
                · have hδs0 : (0 : ℝ) < (δs : ℝ) := by exact_mod_cast hδs
                  linarith [hst]
              · apply max_lt_iff.mpr
                constructor
                · exact hts
                · have hδq' : (0 : ℝ) < (δq : ℝ) := by exact_mod_cast hδq
                  linarith)
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := by
            have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
            have hle := lt_of_le_of_lt (le_max_left (s : ℝ) ((t : ℝ) - (δq : ℝ))) hr1
            linarith
          set q : ℚ≥0 := ⟨r, by exact_mod_cast hr0⟩ with hqdef
          have hqr : ((q : ℚ≥0) : ℝ) = (r : ℝ) := rfl
          have hq1 : (q : ℝ) < (t : ℝ) := by
            rw [hqr]; exact lt_of_lt_of_le hr2 (min_le_right _ _)
          have hq2 : (t : ℝ) - (δq : ℝ) < (q : ℝ) := by
            rw [hqr]
            exact lt_of_lt_of_le
              (lt_of_le_of_lt (le_max_right (s : ℝ) ((t : ℝ) - (δq : ℝ))) hr1)
              (le_refl _)
          have hq3 : (s : ℝ) < (q : ℝ) := by
            rw [hqr]
            exact lt_of_le_of_lt (le_max_left (s : ℝ) ((t : ℝ) - (δq : ℝ))) hr1
          have hq4 : (q : ℝ) < (s : ℝ) + (δs : ℝ) := by
            rw [hqr]; exact lt_of_lt_of_le hr2 (min_le_left _ _)
          have hm1 := hδq' q hq1 hq2
          have hm2 := hδs' q hq3 hq4
          rw [hagree q] at hm1 hm2
          calc massDist (R s) L
              ≤ massDist (R s) (R q) + massDist (R q) L :=
                massDist_triangle _ _ _
            _ < ε / 2 + ε / 2 := by
                have h1 : massDist (R s) (R q) < ε / 2 := by
                  rw [massDist_comm]; exact hm2
                exact add_lt_add h1 hm1
            _ = ε := by ring
    · intro q
      exact (hagree q).symm

/-- §4 helpers. The piece of a rational partition containing `t`
(`t < N`, `r 0 = 0`, `r m = N`, `r` strictly monotone). -/
theorem exists_piece_index {r : ℕ → ℚ≥0} {m : ℕ}
    (hmono : StrictMonoOn r (Set.Iic m)) (hr0 : r 0 = 0) {N : ℕ} (hrm : r m = (N : ℚ≥0))
    {t : Kyprianou.Ch10.Time} (ht : (t : ℝ) < (N : ℝ)) :
    ∃ i : ℕ, i < m ∧ (r i : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < (r (i + 1) : ℝ) := by
  classical
  set S := (Finset.range (m + 1)).filter (fun j => (r j : ℝ) ≤ (t : ℝ)) with hSdef
  have h0 : 0 ∈ S := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hr0]
    have h0r : (((0 : ℚ≥0) : ℝ)) = 0 := by norm_cast
    rw [h0r]
    positivity
  have hne : S.Nonempty := ⟨0, h0⟩
  set i := S.max' hne with hidef
  have hiS : i ∈ S := Finset.max'_mem S hne
  have hi_le : i ≤ m := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hiS
    omega
  have hri : (r i : ℝ) ≤ (t : ℝ) := by
    rw [hSdef, Finset.mem_filter] at hiS
    exact hiS.2
  have him : i < m := by
    by_contra hcon
    push_neg at hcon
    have hieq : i = m := by omega
    rw [hieq, hrm] at hri
    have hNcast : ((N : ℚ≥0) : ℝ) = (N : ℝ) := by norm_cast
    rw [hNcast] at hri
    linarith
  refine ⟨i, him, hri, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : i + 1 ∈ S := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hcon⟩
  have hle := Finset.le_max' S (i + 1) hmem
  omega

/-- Mirror piece index for left limits (`0 < t`, `r 0 = 0`, `r m = N`). -/
theorem exists_piece_index_left {r : ℕ → ℚ≥0} {m : ℕ}
    (hmono : StrictMonoOn r (Set.Iic m)) (hr0 : r 0 = 0) {N : ℕ} (hrm : r m = (N : ℚ≥0))
    {t : Kyprianou.Ch10.Time} (ht0 : 0 < (t : ℝ)) (ht : (t : ℝ) < (N : ℝ)) :
    ∃ i : ℕ, i < m ∧ (r i : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (r (i + 1) : ℝ) := by
  classical
  set S := (Finset.range (m + 1)).filter (fun j => (r j : ℝ) < (t : ℝ)) with hSdef
  have h0 : 0 ∈ S := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hr0]
    have h0r : (((0 : ℚ≥0) : ℝ)) = 0 := by norm_cast
    rw [h0r]
    exact ht0
  have hne : S.Nonempty := ⟨0, h0⟩
  set i := S.max' hne with hidef
  have hiS : i ∈ S := Finset.max'_mem S hne
  have hi_le : i ≤ m := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hiS
    omega
  have hri : (r i : ℝ) < (t : ℝ) := by
    rw [hSdef, Finset.mem_filter] at hiS
    exact hiS.2
  have him : i < m := by
    by_contra hcon
    push_neg at hcon
    have hieq : i = m := by omega
    rw [hieq, hrm] at hri
    have hNcast : ((N : ℚ≥0) : ℝ) = (N : ℝ) := by norm_cast
    rw [hNcast] at hri
    linarith
  refine ⟨i, him, hri, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : i + 1 ∈ S := by
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hcon⟩
  have hle := Finset.le_max' S (i + 1) hmem
  omega

/-- Threshold dichotomy (§7): given (C1) and one no-alternation orientation
(disjunct 1: no `A₁`-point strictly left of an `A₂`-point, so `A₂` lies left
of `A₁`), either every value on the piece is near `v₁`, or there is a
threshold `s*` (the sup of the `A₂`-points) such that values left of `s*`
are near `v₂` and values right of `s*` are near `v₁`. -/
theorem threshold_dichotomy {a : ℚ≥0 → Kyprianou.Ch10.Mass} {r : ℕ → ℚ≥0}
    {j : ℕ} {v₁ v₂ : ℚ≥0} {ε : ℝ}
    (hC1 : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
      massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε)
    (hnoalt : ∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) →
      q < q' → ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
        massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)) :
    (∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε) ∨
    ∃ sstar : ℝ,
      (∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → (q : ℝ) < sstar →
        massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε) ∧
      (∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → sstar < (q : ℝ) →
        massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε) := by
  classical
  set A₂ : Set ℝ := {x | ∃ q : ℚ≥0, (x : ℝ) = (q : ℝ) ∧ r j ≤ q ∧ q ≤ r (j + 1) ∧
    massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
    massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε} with hA₂def
  have hbdd : BddAbove A₂ := by
    refine ⟨(r (j + 1) : ℝ), ?_⟩
    intro x hx
    obtain ⟨q, rfl, -, hq2, -, -⟩ := hx
    exact_mod_cast hq2
  by_cases hA2 : A₂.Nonempty
  · right
    refine ⟨sSup A₂, ?_, ?_⟩
    · -- left of the threshold: near `v₂`
      intro q hq1 hq2 hqlt
      rcases hC1 q hq1 hq2 with h | h
      · by_contra hcon
        have hfar : massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε :=
          le_of_not_gt hcon
        -- `q` would lie in `A₁`; since `(q:ℝ) < sSup A₂`, some `A₂`-point
        -- lies strictly right of `q`, contradicting no-alternation.
        obtain ⟨q₂, hq₂, hq₂lt⟩ := exists_lt_of_lt_csSup hA2 hqlt
        obtain ⟨q₂', rfl, hq₂1, hq₂2, hq₂3, hq₂4⟩ := hq₂
        have hlt : q < q₂' := by exact_mod_cast hq₂lt
        exact hnoalt q q₂' hq1 hq2 hq₂1 hq₂2 hlt ⟨h, hfar, hq₂3, hq₂4⟩
      · exact h
    · -- right of the threshold: near `v₁`
      intro q hq1 hq2 hqgt
      rcases hC1 q hq1 hq2 with h | h
      · exact h
      · by_contra hcon
        have hfar : massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε :=
          le_of_not_gt hcon
        have hmem : (q : ℝ) ∈ A₂ := ⟨q, rfl, hq1, hq2, h, hfar⟩
        have hle := le_csSup hbdd hmem
        linarith
  · left
    intro q hq1 hq2
    rcases hC1 q hq1 hq2 with h | h
    · exact h
    · by_contra hcon
      have hfar : massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε :=
        le_of_not_gt hcon
      have hmem : (q : ℝ) ∈ A₂ := ⟨q, rfl, hq1, hq2, h, hfar⟩
      exact hA2 ⟨(q : ℝ), hmem⟩

/-- Oscillation on the right of `t` (§7): on one side of the threshold the
values are near one centre, so they are `2ε`-close to each other. -/
theorem osc_right_of_noalt {a : ℚ≥0 → Kyprianou.Ch10.Mass} {r : ℕ → ℚ≥0}
    {j : ℕ} {v₁ v₂ : ℚ≥0} {ε : ℝ}
    (hC1 : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
      massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε)
    (hnoalt : ∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) →
      q < q' → ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
        massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε))
    {t : Kyprianou.Ch10.Time}
    (ht0 : (r j : ℝ) ≤ (t : ℝ)) (ht1 : (t : ℝ) < (r (j + 1) : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : ℚ≥0, (t : ℝ) < (q : ℝ) → (q : ℝ) < (t : ℝ) + δ →
      (t : ℝ) < (q' : ℝ) → (q' : ℝ) < (t : ℝ) + δ →
      massDist (a q) (a q') < 2 * ε := by
  rcases threshold_dichotomy hC1 hnoalt with hnear | ⟨sstar, hleft, hright⟩
  · refine ⟨(r (j + 1) : ℝ) - (t : ℝ), by linarith, ?_⟩
    intro q q' hq1 hq2 hq1' hq2'
    have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
      constructor
      · exact_mod_cast (le_trans ht0 (le_of_lt hq1))
      · have hle : (q : ℝ) ≤ (r (j + 1) : ℝ) := by linarith
        exact_mod_cast hle
    have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
      constructor
      · exact_mod_cast (le_trans ht0 (le_of_lt hq1'))
      · have hle : (q' : ℝ) ≤ (r (j + 1) : ℝ) := by linarith
        exact_mod_cast hle
    calc massDist (a q) (a q')
        ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
          massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
      _ < ε + ε := by
          have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < ε := by
            rw [massDist_comm]; exact hnear q' hqmem'.1 hqmem'.2
          exact add_lt_add (hnear q hqmem.1 hqmem.2) h2
      _ = 2 * ε := by ring
  · by_cases hst : sstar ≤ (t : ℝ)
    · refine ⟨(r (j + 1) : ℝ) - (t : ℝ), by linarith, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
        constructor
        · exact_mod_cast (le_trans ht0 (le_of_lt hq1))
        · have hle : (q : ℝ) ≤ (r (j + 1) : ℝ) := by linarith
          exact_mod_cast hle
      have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
        constructor
        · exact_mod_cast (le_trans ht0 (le_of_lt hq1'))
        · have hle : (q' : ℝ) ≤ (r (j + 1) : ℝ) := by linarith
          exact_mod_cast hle
      have hqgt : sstar < (q : ℝ) := lt_of_le_of_lt hst hq1
      have hqgt' : sstar < (q' : ℝ) := lt_of_le_of_lt hst hq1'
      calc massDist (a q) (a q')
          ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
            massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
        _ < ε + ε := by
            have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < ε := by
              rw [massDist_comm]; exact hright q' hqmem'.1 hqmem'.2 hqgt'
            exact add_lt_add (hright q hqmem.1 hqmem.2 hqgt) h2
        _ = 2 * ε := by ring
    · push_neg at hst
      refine ⟨min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)), by
        apply lt_min <;> linarith, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
        constructor
        · exact_mod_cast (le_trans ht0 (le_of_lt hq1))
        · have hle : (q : ℝ) ≤ (r (j + 1) : ℝ) := by
            have hmin : (q : ℝ) < (t : ℝ) + min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) := hq2
            have hml : min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) ≤
                (r (j + 1) : ℝ) - (t : ℝ) := min_le_left _ _
            linarith
          exact_mod_cast hle
      have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
        constructor
        · exact_mod_cast (le_trans ht0 (le_of_lt hq1'))
        · have hle : (q' : ℝ) ≤ (r (j + 1) : ℝ) := by
            have hmin : (q' : ℝ) < (t : ℝ) + min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) := hq2'
            have hml : min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) ≤
                (r (j + 1) : ℝ) - (t : ℝ) := min_le_left _ _
            linarith
          exact_mod_cast hle
      have hqlt : (q : ℝ) < sstar := by
        have hmin : (q : ℝ) < (t : ℝ) + min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) := hq2
        have hmr : min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) ≤
            sstar - (t : ℝ) := min_le_right _ _
        linarith
      have hqlt' : (q' : ℝ) < sstar := by
        have hmin : (q' : ℝ) < (t : ℝ) + min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) := hq2'
        have hmr : min ((r (j + 1) : ℝ) - (t : ℝ)) (sstar - (t : ℝ)) ≤
            sstar - (t : ℝ) := min_le_right _ _
        linarith
      calc massDist (a q) (a q')
          ≤ massDist (a q) (v₂ : Kyprianou.Ch10.Mass) +
            massDist (v₂ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
        _ < ε + ε := by
            have h2 : massDist (v₂ : Kyprianou.Ch10.Mass) (a q') < ε := by
              rw [massDist_comm]; exact hleft q' hqmem'.1 hqmem'.2 hqlt'
            exact add_lt_add (hleft q hqmem.1 hqmem.2 hqlt) h2
        _ = 2 * ε := by ring

/-- Oscillation on the left of `t` (§7, mirror of the right case). -/
theorem osc_left_of_noalt {a : ℚ≥0 → Kyprianou.Ch10.Mass} {r : ℕ → ℚ≥0}
    {j : ℕ} {v₁ v₂ : ℚ≥0} {ε : ℝ}
    (hC1 : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
      massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε)
    (hnoalt : ∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) →
      q < q' → ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
        massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
        massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε))
    {t : Kyprianou.Ch10.Time}
    (ht0 : (r j : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) ≤ (r (j + 1) : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : ℚ≥0, (t : ℝ) - δ < (q : ℝ) → (q : ℝ) < (t : ℝ) →
      (t : ℝ) - δ < (q' : ℝ) → (q' : ℝ) < (t : ℝ) →
      massDist (a q) (a q') < 2 * ε := by
  rcases threshold_dichotomy hC1 hnoalt with hnear | ⟨sstar, hleft, hright⟩
  · refine ⟨(t : ℝ) - (r j : ℝ), by linarith, ?_⟩
    intro q q' hq1 hq2 hq1' hq2'
    have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
      constructor
      · have hle : (r j : ℝ) ≤ (q : ℝ) := by linarith
        exact_mod_cast hle
      · exact_mod_cast (le_trans (le_of_lt hq2) ht1)
    have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
      constructor
      · have hle : (r j : ℝ) ≤ (q' : ℝ) := by linarith
        exact_mod_cast hle
      · exact_mod_cast (le_trans (le_of_lt hq2') ht1)
    calc massDist (a q) (a q')
        ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
          massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
      _ < ε + ε := by
          have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < ε := by
            rw [massDist_comm]; exact hnear q' hqmem'.1 hqmem'.2
          exact add_lt_add (hnear q hqmem.1 hqmem.2) h2
      _ = 2 * ε := by ring
  · by_cases hst : (t : ℝ) ≤ sstar
    · refine ⟨(t : ℝ) - (r j : ℝ), by linarith, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
        constructor
        · have hle : (r j : ℝ) ≤ (q : ℝ) := by linarith
          exact_mod_cast hle
        · exact_mod_cast (le_trans (le_of_lt hq2) ht1)
      have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
        constructor
        · have hle : (r j : ℝ) ≤ (q' : ℝ) := by linarith
          exact_mod_cast hle
        · exact_mod_cast (le_trans (le_of_lt hq2') ht1)
      have hqlt : (q : ℝ) < sstar := lt_of_lt_of_le hq2 hst
      have hqlt' : (q' : ℝ) < sstar := lt_of_lt_of_le hq2' hst
      calc massDist (a q) (a q')
          ≤ massDist (a q) (v₂ : Kyprianou.Ch10.Mass) +
            massDist (v₂ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
        _ < ε + ε := by
            have h2 : massDist (v₂ : Kyprianou.Ch10.Mass) (a q') < ε := by
              rw [massDist_comm]; exact hleft q' hqmem'.1 hqmem'.2 hqlt'
            exact add_lt_add (hleft q hqmem.1 hqmem.2 hqlt) h2
        _ = 2 * ε := by ring
    · push_neg at hst
      refine ⟨min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar), by
        apply lt_min <;> linarith, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have hqmem : r j ≤ q ∧ q ≤ r (j + 1) := by
        constructor
        · have hle : (r j : ℝ) ≤ (q : ℝ) := by
            have hmin : (t : ℝ) - min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) < (q : ℝ) := hq1
            have hml : min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) ≤
                (t : ℝ) - (r j : ℝ) := min_le_left _ _
            linarith
          exact_mod_cast hle
        · exact_mod_cast (le_trans (le_of_lt hq2) ht1)
      have hqmem' : r j ≤ q' ∧ q' ≤ r (j + 1) := by
        constructor
        · have hle : (r j : ℝ) ≤ (q' : ℝ) := by
            have hmin : (t : ℝ) - min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) < (q' : ℝ) := hq1'
            have hml : min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) ≤
                (t : ℝ) - (r j : ℝ) := min_le_left _ _
            linarith
          exact_mod_cast hle
        · exact_mod_cast (le_trans (le_of_lt hq2') ht1)
      have hqgt : sstar < (q : ℝ) := by
        have hmin : (t : ℝ) - min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) < (q : ℝ) := hq1
        have hmr : min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) ≤
            (t : ℝ) - sstar := min_le_right _ _
        linarith
      have hqgt' : sstar < (q' : ℝ) := by
        have hmin : (t : ℝ) - min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) < (q' : ℝ) := hq1'
        have hmr : min ((t : ℝ) - (r j : ℝ)) ((t : ℝ) - sstar) ≤
            (t : ℝ) - sstar := min_le_right _ _
        linarith
      calc massDist (a q) (a q')
          ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
            massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
        _ < ε + ε := by
            have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < ε := by
              rw [massDist_comm]; exact hright q' hqmem'.1 hqmem'.2 hqgt'
            exact add_lt_add (hright q hqmem.1 hqmem.2 hqgt) h2
        _ = 2 * ε := by ring

/-- Oscillation bound from TC''' (§7): for `t` and `ε > 0` there is a
right-neighbourhood of `t` on which rational values are `ε`-close. -/
theorem tcTriplePrime_osc_right {a : ℚ≥0 → Kyprianou.Ch10.Mass}
    (htc : tcTriplePrime a) (t : Kyprianou.Ch10.Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : ℚ≥0, (t : ℝ) < (q : ℝ) → (q : ℝ) < (t : ℝ) + δ →
      (t : ℝ) < (q' : ℝ) → (q' : ℝ) < (t : ℝ) + δ →
      massDist (a q) (a q') < ε := by
  obtain ⟨k', hk'6, hk'pos⟩ : ∃ k' : ℕ, 6 / (k' : ℝ) < ε ∧ 0 < k' := by
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / ε)
    refine ⟨n + 1, ?_, Nat.succ_pos n⟩
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h6 : (6 : ℝ) / ε < ((n + 1 : ℕ) : ℝ) := by
      have hn' : (6 : ℝ) / ε < (n : ℝ) := hn
      have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      linarith
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h6
    rw [mul_comm]
    exact h6
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (t : ℝ) < (N : ℝ) := ⟨⌈(t : ℝ)⌉₊ + 1, by
    have h1 := Nat.le_ceil (t : ℝ)
    have h2 : ((⌈(t : ℝ)⌉₊ : ℕ) : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith⟩
  obtain ⟨m, r, hr0, hrm, hmono, hpiece⟩ := htc.1 N k' hk'pos
  obtain ⟨i, him, hri, hri1⟩ := exists_piece_index hmono hr0 hrm hN
  obtain ⟨v₁, v₂, hv⟩ := hpiece i him
  obtain ⟨hC1, hC2⟩ := hv
  have hkpos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'pos
  have h13 : (1 : ℝ) / (k' : ℝ) ≤ 3 / (k' : ℝ) := by
    have h1 : (1 : ℝ) / (k' : ℝ) = 1 * (1 / (k' : ℝ)) := by ring
    have h3 : (3 : ℝ) / (k' : ℝ) = 3 * (1 / (k' : ℝ)) := by ring
    rw [h1, h3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  by_cases hclose : massDist (v₁ : Kyprianou.Ch10.Mass) (v₂ : Kyprianou.Ch10.Mass) ≤
      2 / (k' : ℝ)
  · refine ⟨(r (i + 1) : ℝ) - (t : ℝ), by linarith, ?_⟩
    intro q q' hq1 hq2 hq1' hq2'
    have hqmem : r i ≤ q ∧ q ≤ r (i + 1) := by
      constructor
      · exact_mod_cast (le_trans hri (le_of_lt hq1))
      · have hle : (q : ℝ) ≤ (r (i + 1) : ℝ) := by linarith
        exact_mod_cast hle
    have hqmem' : r i ≤ q' ∧ q' ≤ r (i + 1) := by
      constructor
      · exact_mod_cast (le_trans hri (le_of_lt hq1'))
      · have hle : (q' : ℝ) ≤ (r (i + 1) : ℝ) := by linarith
        exact_mod_cast hle
    have hqnear : massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < 3 / (k' : ℝ) := by
      rcases hC1 q hqmem.1 hqmem.2 with h | h
      · exact lt_of_lt_of_le h h13
      · calc massDist (a q) (v₁ : Kyprianou.Ch10.Mass)
            ≤ massDist (a q) (v₂ : Kyprianou.Ch10.Mass) +
              massDist (v₂ : Kyprianou.Ch10.Mass) (v₁ : Kyprianou.Ch10.Mass) :=
              massDist_triangle _ _ _
          _ < 1 / (k' : ℝ) + 2 / (k' : ℝ) := by
              apply add_lt_add_of_lt_of_le h
              rw [massDist_comm]
              exact hclose
          _ = 3 / (k' : ℝ) := by rw [← add_div]; norm_num
    have hqnear' : massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < 3 / (k' : ℝ) := by
      rcases hC1 q' hqmem'.1 hqmem'.2 with h | h
      · exact lt_of_lt_of_le h h13
      · calc massDist (a q') (v₁ : Kyprianou.Ch10.Mass)
            ≤ massDist (a q') (v₂ : Kyprianou.Ch10.Mass) +
              massDist (v₂ : Kyprianou.Ch10.Mass) (v₁ : Kyprianou.Ch10.Mass) :=
              massDist_triangle _ _ _
          _ < 1 / (k' : ℝ) + 2 / (k' : ℝ) := by
              apply add_lt_add_of_lt_of_le h
              rw [massDist_comm]
              exact hclose
          _ = 3 / (k' : ℝ) := by rw [← add_div]; norm_num
    calc massDist (a q) (a q')
        ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
          massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
      _ < 3 / (k' : ℝ) + 3 / (k' : ℝ) := by
          have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < 3 / (k' : ℝ) := by
            rw [massDist_comm]; exact hqnear'
          exact add_lt_add hqnear h2
      _ = 6 / (k' : ℝ) := by rw [← add_div]; norm_num
      _ < ε := hk'6
  · push_neg at hclose
    have hεk : (0 : ℝ) < 1 / (k' : ℝ) := by positivity
    rcases hC2 with hnoalt | hnoalt
    · obtain ⟨δ, hδ, hδ'⟩ := osc_right_of_noalt (ε := 1 / (k' : ℝ))
        hC1 hnoalt hri hri1
      refine ⟨δ, hδ, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have h := hδ' q q' hq1 hq2 hq1' hq2'
      calc massDist (a q) (a q') < 2 * (1 / (k' : ℝ)) := h
        _ = 2 / (k' : ℝ) := by field_simp
        _ < 6 / (k' : ℝ) := by
            apply (div_lt_div_iff_of_pos_right hkpos).mpr
            norm_num
        _ < ε := hk'6
    · obtain ⟨δ, hδ, hδ'⟩ := osc_right_of_noalt (ε := 1 / (k' : ℝ))
        (fun q h1 h2 => (hC1 q h1 h2).symm) hnoalt hri hri1
      refine ⟨δ, hδ, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have h := hδ' q q' hq1 hq2 hq1' hq2'
      calc massDist (a q) (a q') < 2 * (1 / (k' : ℝ)) := h
        _ = 2 / (k' : ℝ) := by field_simp
        _ < 6 / (k' : ℝ) := by
            apply (div_lt_div_iff_of_pos_right hkpos).mpr
            norm_num
        _ < ε := hk'6

/-- Oscillation bound from TC''' on the left of `t` (§7 mirror, `0 < t`). -/
theorem tcTriplePrime_osc_left {a : ℚ≥0 → Kyprianou.Ch10.Mass}
    (htc : tcTriplePrime a) {t : Kyprianou.Ch10.Time} (ht0 : 0 < (t : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : ℚ≥0, (t : ℝ) - δ < (q : ℝ) → (q : ℝ) < (t : ℝ) →
      (t : ℝ) - δ < (q' : ℝ) → (q' : ℝ) < (t : ℝ) →
      massDist (a q) (a q') < ε := by
  obtain ⟨k', hk'6, hk'pos⟩ : ∃ k' : ℕ, 6 / (k' : ℝ) < ε ∧ 0 < k' := by
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / ε)
    refine ⟨n + 1, ?_, Nat.succ_pos n⟩
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h6 : (6 : ℝ) / ε < ((n + 1 : ℕ) : ℝ) := by
      have hn' : (6 : ℝ) / ε < (n : ℝ) := hn
      have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      linarith
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h6
    rw [mul_comm]
    exact h6
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (t : ℝ) < (N : ℝ) := ⟨⌈(t : ℝ)⌉₊ + 1, by
    have h1 := Nat.le_ceil (t : ℝ)
    have h2 : ((⌈(t : ℝ)⌉₊ : ℕ) : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith⟩
  obtain ⟨m, r, hr0, hrm, hmono, hpiece⟩ := htc.1 N k' hk'pos
  obtain ⟨i, him, hri, hri1⟩ := exists_piece_index_left hmono hr0 hrm ht0 hN
  obtain ⟨v₁, v₂, hv⟩ := hpiece i him
  obtain ⟨hC1, hC2⟩ := hv
  have hkpos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'pos
  have h13 : (1 : ℝ) / (k' : ℝ) ≤ 3 / (k' : ℝ) := by
    have h1 : (1 : ℝ) / (k' : ℝ) = 1 * (1 / (k' : ℝ)) := by ring
    have h3 : (3 : ℝ) / (k' : ℝ) = 3 * (1 / (k' : ℝ)) := by ring
    rw [h1, h3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  by_cases hclose : massDist (v₁ : Kyprianou.Ch10.Mass) (v₂ : Kyprianou.Ch10.Mass) ≤
      2 / (k' : ℝ)
  · refine ⟨(t : ℝ) - (r i : ℝ), by linarith, ?_⟩
    intro q q' hq1 hq2 hq1' hq2'
    have hqmem : r i ≤ q ∧ q ≤ r (i + 1) := by
      constructor
      · have hle : (r i : ℝ) ≤ (q : ℝ) := by linarith
        exact_mod_cast hle
      · exact_mod_cast (le_trans (le_of_lt hq2) hri1)
    have hqmem' : r i ≤ q' ∧ q' ≤ r (i + 1) := by
      constructor
      · have hle : (r i : ℝ) ≤ (q' : ℝ) := by linarith
        exact_mod_cast hle
      · exact_mod_cast (le_trans (le_of_lt hq2') hri1)
    have hqnear : massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < 3 / (k' : ℝ) := by
      rcases hC1 q hqmem.1 hqmem.2 with h | h
      · exact lt_of_lt_of_le h h13
      · calc massDist (a q) (v₁ : Kyprianou.Ch10.Mass)
            ≤ massDist (a q) (v₂ : Kyprianou.Ch10.Mass) +
              massDist (v₂ : Kyprianou.Ch10.Mass) (v₁ : Kyprianou.Ch10.Mass) :=
              massDist_triangle _ _ _
          _ < 1 / (k' : ℝ) + 2 / (k' : ℝ) := by
              apply add_lt_add_of_lt_of_le h
              rw [massDist_comm]
              exact hclose
          _ = 3 / (k' : ℝ) := by rw [← add_div]; norm_num
    have hqnear' : massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < 3 / (k' : ℝ) := by
      rcases hC1 q' hqmem'.1 hqmem'.2 with h | h
      · exact lt_of_lt_of_le h h13
      · calc massDist (a q') (v₁ : Kyprianou.Ch10.Mass)
            ≤ massDist (a q') (v₂ : Kyprianou.Ch10.Mass) +
              massDist (v₂ : Kyprianou.Ch10.Mass) (v₁ : Kyprianou.Ch10.Mass) :=
              massDist_triangle _ _ _
          _ < 1 / (k' : ℝ) + 2 / (k' : ℝ) := by
              apply add_lt_add_of_lt_of_le h
              rw [massDist_comm]
              exact hclose
          _ = 3 / (k' : ℝ) := by rw [← add_div]; norm_num
    calc massDist (a q) (a q')
        ≤ massDist (a q) (v₁ : Kyprianou.Ch10.Mass) +
          massDist (v₁ : Kyprianou.Ch10.Mass) (a q') := massDist_triangle _ _ _
      _ < 3 / (k' : ℝ) + 3 / (k' : ℝ) := by
          have h2 : massDist (v₁ : Kyprianou.Ch10.Mass) (a q') < 3 / (k' : ℝ) := by
            rw [massDist_comm]; exact hqnear'
          exact add_lt_add hqnear h2
      _ = 6 / (k' : ℝ) := by rw [← add_div]; norm_num
      _ < ε := hk'6
  · push_neg at hclose
    have hεk : (0 : ℝ) < 1 / (k' : ℝ) := by positivity
    rcases hC2 with hnoalt | hnoalt
    · obtain ⟨δ, hδ, hδ'⟩ := osc_left_of_noalt (ε := 1 / (k' : ℝ))
        hC1 hnoalt hri hri1
      refine ⟨δ, hδ, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have h := hδ' q q' hq1 hq2 hq1' hq2'
      calc massDist (a q) (a q') < 2 * (1 / (k' : ℝ)) := h
        _ = 2 / (k' : ℝ) := by field_simp
        _ < 6 / (k' : ℝ) := by
            apply (div_lt_div_iff_of_pos_right hkpos).mpr
            norm_num
        _ < ε := hk'6
    · obtain ⟨δ, hδ, hδ'⟩ := osc_left_of_noalt (ε := 1 / (k' : ℝ))
        (fun q h1 h2 => (hC1 q h1 h2).symm) hnoalt hri hri1
      refine ⟨δ, hδ, ?_⟩
      intro q q' hq1 hq2 hq1' hq2'
      have h := hδ' q q' hq1 hq2 hq1' hq2'
      calc massDist (a q) (a q') < 2 * (1 / (k' : ℝ)) := h
        _ = 2 / (k' : ℝ) := by field_simp
        _ < 6 / (k' : ℝ) := by
            apply (div_lt_div_iff_of_pos_right hkpos).mpr
            norm_num
        _ < ε := hk'6

/-- Right-limit existence from TC''' (§7): values along a rational sequence
tending to `t` from above are Cauchy in `φ`-coordinates, hence converge;
`R t := psi L` satisfies `ratRightLim`. -/
theorem ratRightLim_exists_of_tcTriplePrime {a : ℚ≥0 → Kyprianou.Ch10.Mass}
    (htc : tcTriplePrime a) (t : Kyprianou.Ch10.Time) :
    ∃ R : Kyprianou.Ch10.Mass, ratRightLim a t R := by
  have hseq : ∀ n : ℕ, ∃ q : ℚ≥0, (t : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    refine ⟨⟨r, by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      exact_mod_cast (le_of_lt (lt_of_le_of_lt ht0 hr1))⟩, ?_, ?_⟩
    · exact_mod_cast hr1
    · exact_mod_cast hr2
  choose qn hq1 hq2 using hseq
  have hcauchy : CauchySeq (fun n => phi (a (qn n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := tcTriplePrime_osc_right htc t hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ((N : ℝ) + 1) < δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith [hN, hδ]
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hqn : (t : ℝ) < (qn n : ℝ) ∧ (qn n : ℝ) < (t : ℝ) + δ := by
      refine ⟨hq1 n, ?_⟩
      have h1 : (qn n : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) := hq2 n
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ := le_of_lt hN
      linarith
    have hqm : (t : ℝ) < (qn m : ℝ) ∧ (qn m : ℝ) < (t : ℝ) + δ := by
      refine ⟨hq1 m, ?_⟩
      have h1 : (qn m : ℝ) < (t : ℝ) + 1 / ((m : ℝ) + 1) := hq2 m
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hle : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ := le_of_lt hN
      linarith
    have hmd := hδ' (qn n) (qn m) hqn.1 hqn.2 hqm.1 hqm.2
    rw [Real.dist_eq, ← massDist_eq_phi]
    exact hmd
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLmem : L ∈ Set.Icc (0 : ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto hL
    filter_upwards with n
    exact phi_mem_Icc (a (qn n))
  refine ⟨psi L, ?_⟩
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := tcTriplePrime_osc_right htc t (show (0 : ℝ) < ε / 2 by linarith)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₀, hN₀⟩ := hL (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1 / ((N₁ : ℝ) + 1) < δ₁ := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ₁)
    refine ⟨N₁, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N₁ : ℝ) + 1)]
    rw [div_lt_iff₀ hδ₁] at hN₁
    nlinarith [hN₁, hδ₁]
  set N := max N₀ N₁ with hNdef
  obtain ⟨δq, hδq0, hδq1⟩ : ∃ δq : ℚ, 0 < (δq : ℝ) ∧
      (δq : ℝ) < min δ₁ ((qn N : ℝ) - (t : ℝ)) :=
    exists_rat_btwn (lt_min hδ₁ (by linarith [hq1 N]))
  refine ⟨δq, by exact_mod_cast hδq0, ?_⟩
  intro q hq1' hq2'
  have hmd1 : massDist (a q) (a (qn N)) < ε / 2 := by
    exact hδ₁' q (qn N) hq1'
      (by
        have h1 : (q : ℝ) < (t : ℝ) + (δq : ℝ) := hq2'
        have h2 : (δq : ℝ) < δ₁ := lt_of_lt_of_le hδq1 (min_le_left _ _)
        linarith)
      (hq1 N)
      (by
        have h2 : (qn N : ℝ) < (t : ℝ) + 1 / ((N : ℝ) + 1) := hq2 N
        have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ₁ := by
          have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            have hNN : (N₁ : ℝ) ≤ (N : ℝ) := by
              rw [hNdef]
              exact_mod_cast le_max_right N₀ N₁
            linarith
          exact le_trans hle (le_of_lt hN₁)
        linarith)
  have hmd2 : massDist (a (qn N)) (psi L) < ε / 2 := by
    have hconv := hN₀ N (by rw [hNdef]; exact le_max_left N₀ N₁)
    rw [Real.dist_eq] at hconv
    have hphi : phi (psi L) = L := phi_psi hLmem.1 hLmem.2
    calc massDist (a (qn N)) (psi L) = |phi (a (qn N)) - phi (psi L)| :=
        massDist_eq_phi _ _
      _ = |phi (a (qn N)) - L| := by rw [hphi]
      _ < ε / 2 := hconv
  calc massDist (a q) (psi L)
      ≤ massDist (a q) (a (qn N)) + massDist (a (qn N)) (psi L) :=
        massDist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmd1 hmd2
    _ = ε := by ring

/-- Left-limit existence from TC''' (§7 mirror, `0 < t`). -/
theorem ratLeftLim_exists_of_tcTriplePrime {a : ℚ≥0 → Kyprianou.Ch10.Mass}
    (htc : tcTriplePrime a) {t : Kyprianou.Ch10.Time} (ht0 : 0 < (t : ℝ)) :
    ∃ L : Kyprianou.Ch10.Mass, ratLeftLim a t L := by
  have hseq : ∀ n : ℕ, ∃ q : ℚ≥0, (t : ℝ) - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧
      (q : ℝ) < (t : ℝ) := by
    intro n
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show
        max (0 : ℝ) ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (t : ℝ) by
      apply max_lt_iff.mpr
      constructor
      · exact ht0
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    refine ⟨⟨r, by
      have hle := le_max_left (0 : ℝ) ((t : ℝ) - 1 / ((n : ℝ) + 1))
      exact_mod_cast (le_trans hle (le_of_lt hr1))⟩, ?_, ?_⟩
    · have hle := lt_of_le_of_lt (le_max_right (0 : ℝ)
        ((t : ℝ) - 1 / ((n : ℝ) + 1))) hr1
      exact_mod_cast hle
    · exact_mod_cast hr2
  choose qn hq1 hq2 using hseq
  have hcauchy : CauchySeq (fun n => phi (a (qn n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := tcTriplePrime_osc_left htc ht0 hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ((N : ℝ) + 1) < δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith [hN, hδ]
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hqn : (t : ℝ) - δ < (qn n : ℝ) ∧ (qn n : ℝ) < (t : ℝ) := by
      refine ⟨?_, hq2 n⟩
      have h1 : (t : ℝ) - 1 / ((n : ℝ) + 1) < (qn n : ℝ) := hq1 n
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ := le_of_lt hN
      linarith
    have hqm : (t : ℝ) - δ < (qn m : ℝ) ∧ (qn m : ℝ) < (t : ℝ) := by
      refine ⟨?_, hq2 m⟩
      have h1 : (t : ℝ) - 1 / ((m : ℝ) + 1) < (qn m : ℝ) := hq1 m
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hle : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ := le_of_lt hN
      linarith
    have hmd := hδ' (qn n) (qn m) hqn.1 hqn.2 hqm.1 hqm.2
    rw [Real.dist_eq, ← massDist_eq_phi]
    exact hmd
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLmem : L ∈ Set.Icc (0 : ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto hL
    filter_upwards with n
    exact phi_mem_Icc (a (qn n))
  refine ⟨psi L, ?_⟩
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := tcTriplePrime_osc_left htc ht0 (show (0 : ℝ) < ε / 2 by linarith)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₀, hN₀⟩ := hL (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1 / ((N₁ : ℝ) + 1) < δ₁ := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ₁)
    refine ⟨N₁, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N₁ : ℝ) + 1)]
    rw [div_lt_iff₀ hδ₁] at hN₁
    nlinarith [hN₁, hδ₁]
  set N := max N₀ N₁ with hNdef
  obtain ⟨δq, hδq0, hδq1⟩ : ∃ δq : ℚ, 0 < (δq : ℝ) ∧
      (δq : ℝ) < min δ₁ ((t : ℝ) - (qn N : ℝ)) :=
    exists_rat_btwn (lt_min hδ₁ (by linarith [hq2 N]))
  refine ⟨δq, by exact_mod_cast hδq0, ?_⟩
  intro q hq1' hq2'
  have hmd1 : massDist (a q) (a (qn N)) < ε / 2 := by
    exact hδ₁' q (qn N)
      (by
        have h1 : (t : ℝ) - (δq : ℝ) < (q : ℝ) := hq2'
        have h2 : (δq : ℝ) < δ₁ := lt_of_lt_of_le hδq1 (min_le_left _ _)
        linarith)
      hq1'
      (by
        have h2 : (t : ℝ) - 1 / ((N : ℝ) + 1) < (qn N : ℝ) := hq1 N
        have h3 : (1 : ℝ) / ((N : ℝ) + 1) ≤ δ₁ := by
          have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            have hNN : (N₁ : ℝ) ≤ (N : ℝ) := by
              rw [hNdef]
              exact_mod_cast le_max_right N₀ N₁
            linarith
          exact le_trans hle (le_of_lt hN₁)
        linarith)
      (hq2 N)
  have hmd2 : massDist (a (qn N)) (psi L) < ε / 2 := by
    have hconv := hN₀ N (by rw [hNdef]; exact le_max_left N₀ N₁)
    rw [Real.dist_eq] at hconv
    have hphi : phi (psi L) = L := phi_psi hLmem.1 hLmem.2
    calc massDist (a (qn N)) (psi L) = |phi (a (qn N)) - phi (psi L)| :=
        massDist_eq_phi _ _
      _ = |phi (a (qn N)) - L| := by rw [hphi]
      _ < ε / 2 := hconv
  calc massDist (a q) (psi L)
      ≤ massDist (a q) (a (qn N)) + massDist (a (qn N)) (psi L) :=
        massDist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmd1 hmd2
    _ = ε := by ring

/-- §4. TC''' ⇒ S (VERDICT.md §7): right limits, left limits and agreement
at rationals give a cadlag extension via Lemma 1. -/
theorem tcTriplePrime_imp_cadlagSkeleton (a : ℚ≥0 → Kyprianou.Ch10.Mass) :
    tcTriplePrime a → cadlagSkeleton a := by
  intro htc
  have hRex : ∀ t : Kyprianou.Ch10.Time, ∃ R : Kyprianou.Ch10.Mass, ratRightLim a t R :=
    fun t => ratRightLim_exists_of_tcTriplePrime htc t
  choose R hR using hRex
  have hLex : ∀ t : Kyprianou.Ch10.Time, 0 < t →
      ∃ L : Kyprianou.Ch10.Mass, ratLeftLim a t L :=
    fun t ht => ratLeftLim_exists_of_tcTriplePrime htc ht
  have hL := hLex
  have hagree : ∀ q : ℚ≥0, a q = R (q : Kyprianou.Ch10.Time) := by
    intro q
    apply massDist_eq_zero.mp
    by_contra hne
    have hpos : 0 < massDist (a q) (R (q : Kyprianou.Ch10.Time)) :=
      lt_of_le_of_ne' (massDist_nonneg _ _) hne
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hR (q : Kyprianou.Ch10.Time)
      (massDist (a q) (R (q : Kyprianou.Ch10.Time)) / 2) (by linarith)
    obtain ⟨k, hkpos, hk⟩ : ∃ k : ℕ, 0 < k ∧
        1 / (k : ℝ) < massDist (a q) (R (q : Kyprianou.Ch10.Time)) / 2 := by
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / massDist (a q) (R (q : Kyprianou.Ch10.Time)))
      refine ⟨k + 1, Nat.succ_pos k, ?_⟩
      have hposk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h6 : (2 : ℝ) / massDist (a q) (R (q : Kyprianou.Ch10.Time)) < ((k + 1 : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) / massDist (a q) (R (q : Kyprianou.Ch10.Time)) < (k : ℝ) := hk
        have h2 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        linarith
      rw [div_lt_iff₀ hposk]
      rw [div_lt_iff₀ hpos] at h6
      nlinarith [h6, hpos]
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := htc.2 q k hkpos
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (q : ℝ) < (q : ℝ) +
        min (δ₁ : ℝ) (δ₂ : ℝ) by
      have hmin : (0 : ℝ) < min (δ₁ : ℝ) (δ₂ : ℝ) :=
        lt_min (by exact_mod_cast hδ₁) (by exact_mod_cast hδ₂)
      linarith)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      linarith
    set q' : ℚ≥0 := ⟨r, by exact_mod_cast hr0⟩ with hq'def
    have hqr : ((q' : ℚ≥0) : ℝ) = (r : ℝ) := rfl
    have hq'1 : (q : ℝ) < (q' : ℝ) := by rw [hqr]; exact hr1
    have hq'2 : (q' : ℝ) < (q : ℝ) + (δ₁ : ℝ) := by
      rw [hqr]
      have hle : min (δ₁ : ℝ) (δ₂ : ℝ) ≤ (δ₁ : ℝ) := min_le_left _ _
      linarith [hr2]
    have hq'3 : (q' : ℝ) < (q : ℝ) + (δ₂ : ℝ) := by
      rw [hqr]
      have hle : min (δ₁ : ℝ) (δ₂ : ℝ) ≤ (δ₂ : ℝ) := min_le_right _ _
      linarith [hr2]
    have hcoeq : (((q : Kyprianou.Ch10.Time)) : ℝ) = (q : ℝ) := by norm_cast
    have hm1 := hδ₁' q' (by rw [hcoeq]; exact hq'1) (by rw [hcoeq]; exact hq'2)
    have hm2 := hδ₂' q' (by exact_mod_cast hq'1)
      (by
        have h3 : ((q' : ℚ≥0) : ℝ) < (q : ℝ) + (δ₂ : ℝ) := hq'3
        exact_mod_cast h3)
    have hm2' : massDist (a q) (a q') < massDist (a q) (R (q : Kyprianou.Ch10.Time)) / 2 := by
      rw [massDist_comm]
      exact lt_trans hm2 hk
    have hlt : massDist (a q) (R (q : Kyprianou.Ch10.Time)) <
        massDist (a q) (R (q : Kyprianou.Ch10.Time)) := by
      calc massDist (a q) (R (q : Kyprianou.Ch10.Time))
          ≤ massDist (a q) (a q') + massDist (a q') (R (q : Kyprianou.Ch10.Time)) :=
            massDist_triangle _ _ _
        _ < massDist (a q) (R (q : Kyprianou.Ch10.Time)) / 2 +
            massDist (a q) (R (q : Kyprianou.Ch10.Time)) / 2 :=
            add_lt_add hm2' hm1
        _ = massDist (a q) (R (q : Kyprianou.Ch10.Time)) := by ring
    exact lt_irrefl _ hlt
  exact (lemma1 a).mpr ⟨R, hR, hL, hagree⟩

/-- §5 helper: one-sided δ-neighbourhoods at `t` (right-continuity + left
limit), with the two centres `cL` (left limit) and `cR = g t`. -/
theorem exists_delta_left_right {g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    (hg : IsCadlag g) (t : Kyprianou.Ch10.Time) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ cL cR : Kyprianou.Ch10.Mass,
      (∀ s : Kyprianou.Ch10.Time, (s : ℝ) < (t : ℝ) → (t : ℝ) - δ < (s : ℝ) →
        massDist (g s) cL < η) ∧
      (∀ s : Kyprianou.Ch10.Time, (t : ℝ) ≤ (s : ℝ) → (s : ℝ) < (t : ℝ) + δ →
        massDist (g s) cR < η) := by
  obtain ⟨δR, hδR, hR⟩ := (tendsto_nhdsWithin_Ici_iff_massDist.mp (hg t).1) η hη
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨min 1 δR, lt_min (by norm_num) hδR, g 0, g 0, ?_, ?_⟩
    · intro s hs _
      have h0s : (0 : ℝ) ≤ (s : ℝ) := by positivity
      have h0r : (((0 : Kyprianou.Ch10.Time)) : ℝ) = 0 := by norm_cast
      rw [h0r] at hs
      linarith
    · intro s hts hst
      apply hR s hts
      have hle : min (1 : ℝ) δR ≤ δR := min_le_right _ _
      linarith
  · have ht : 0 < t :=
      lt_of_le_of_ne (by positivity : (0 : Kyprianou.Ch10.Time) ≤ t) (Ne.symm ht0)
    obtain ⟨L, hL⟩ := (hg t).2
    obtain ⟨δL, hδL, hL'⟩ := (tendsto_nhdsWithin_Iio_iff_massDist.mp hL) η hη
    refine ⟨min δR δL, lt_min hδR hδL, L, g t, ?_, ?_⟩
    · intro s hs1 hs2
      apply hL' s hs1
      have hle : min δR δL ≤ δL := min_le_right _ _
      linarith
    · intro s hs1 hs2
      apply hR s hs1
      have hle : min δR δL ≤ δR := min_le_left _ _
      linarith

/-- No element of `C` lies strictly between two consecutive elements of the
sorted list of `C`. -/
theorem not_mem_between_of_sorted {C : Finset ℝ} {s : List ℝ} (hs : s = C.sort (· ≤ ·))
    (hsort : s.SortedLT) {a : ℝ} (ha : a ∈ C) {j : ℕ} (hj : j + 1 < s.length) :
    ¬ (s.getD j 0 < a ∧ a < s.getD (j + 1) 0) := by
  intro ⟨h1, h2⟩
  have haS : a ∈ s := by
    rw [hs]
    exact (Finset.mem_sort (· ≤ ·)).mpr ha
  rw [List.mem_iff_getElem] at haS
  obtain ⟨k, hk, hka⟩ := haS
  have hkd : s.getD k 0 = a := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hka
  rw [List.sortedLT_iff_pairwise] at hsort
  rw [List.pairwise_iff_getElem] at hsort
  have hjk : j < k := by
    by_contra hcon
    push_neg at hcon
    have hle : s.getD k 0 ≤ s.getD j 0 := by
      rcases eq_or_lt_of_le hcon with h | h
      · subst h; exact le_refl _
      · have hlt := hsort k j hk (by omega : j < s.length) h
        have e1 : s.getD k 0 = s[k]'hk := List.getD_eq_getElem _ _ hk
        have e2 : s.getD j 0 = s[j]'(by omega : j < s.length) :=
          List.getD_eq_getElem _ _ (by omega : j < s.length)
        rw [e1, e2]
        exact le_of_lt hlt
    rw [hkd] at hle
    linarith
  have hkj : k < j + 1 := by
    by_contra hcon
    push_neg at hcon
    have hle : s.getD (j + 1) 0 ≤ s.getD k 0 := by
      rcases eq_or_lt_of_le hcon with h | h
      · subst h; exact le_refl _
      · have hlt := hsort (j + 1) k hj (by omega : k < s.length) h
        have e1 : s.getD (j + 1) 0 = s[j + 1]'hj := List.getD_eq_getElem _ _ hj
        have e2 : s.getD k 0 = s[k]'(by omega : k < s.length) :=
          List.getD_eq_getElem _ _ (by omega : k < s.length)
        rw [e1, e2]
        exact le_of_lt hlt
    rw [hkd] at hle
    linarith
  omega

/-- Regulated-partition lemma (§8): a cadlag function on `[0, N]` (`0 < N`)
admits a finite real partition whose open pieces have oscillation `< η`. -/
theorem regulated_partition {g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    (hg : IsCadlag g) {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    ∃ s : List ℝ, s.SortedLT ∧ s.length ≥ 2 ∧
      s.getD 0 0 = 0 ∧ s.getD (s.length - 1) 0 = (N : ℝ) ∧
      (∀ j, j < s.length → 0 ≤ s.getD j 0 ∧ s.getD j 0 ≤ (N : ℝ)) ∧
      ∀ j, j + 1 < s.length → ∀ x y : Kyprianou.Ch10.Time,
        (s.getD j 0 : ℝ) < (x : ℝ) → (x : ℝ) < (s.getD (j + 1) 0 : ℝ) →
        (s.getD j 0 : ℝ) < (y : ℝ) → (y : ℝ) < (s.getD (j + 1) 0 : ℝ) →
        massDist (g x) (g y) < η := by
  have hη2 : (0 : ℝ) < η / 2 := by linarith
  have hδ : ∀ t : Kyprianou.Ch10.Time, ∃ δ : ℝ, 0 < δ ∧
      ∃ cL cR : Kyprianou.Ch10.Mass,
        (∀ s : Kyprianou.Ch10.Time, (s : ℝ) < (t : ℝ) → (t : ℝ) - δ < (s : ℝ) →
          massDist (g s) cL < η / 2) ∧
        (∀ s : Kyprianou.Ch10.Time, (t : ℝ) ≤ (s : ℝ) → (s : ℝ) < (t : ℝ) + δ →
          massDist (g s) cR < η / 2) :=
    fun t => exists_delta_left_right hg t hη2
  choose δ hδpos cL cR hL hR using hδ
  set ι := {t : Kyprianou.Ch10.Time // (t : ℝ) ≤ (N : ℝ)} with hιdef
  have hcover : Set.Icc (0 : ℝ) (N : ℝ) ⊆
      ⋃ t : ι, Set.Ioo (((t : Kyprianou.Ch10.Time) : ℝ) - δ (t : Kyprianou.Ch10.Time))
        (((t : Kyprianou.Ch10.Time) : ℝ) + δ (t : Kyprianou.Ch10.Time)) := by
    intro x hx
    obtain ⟨hx0, hxN⟩ := hx
    refine Set.mem_iUnion.mpr ⟨⟨⟨x, hx0⟩, hxN⟩, ?_⟩
    have hpos := hδpos ⟨x, hx0⟩
    show x - δ ⟨x, hx0⟩ < x ∧ x < x + δ ⟨x, hx0⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ι => Set.Ioo (((t : Kyprianou.Ch10.Time) : ℝ) - δ (t : Kyprianou.Ch10.Time))
      (((t : Kyprianou.Ch10.Time) : ℝ) + δ (t : Kyprianou.Ch10.Time)))
    (fun _ => isOpen_Ioo) hcover
  set C : Finset ℝ := {0, (N : ℝ)} ∪
    T.image (fun t : ι => ((t : Kyprianou.Ch10.Time) : ℝ)) ∪
    T.image (fun t : ι => max 0 (((t : Kyprianou.Ch10.Time) : ℝ) - δ (t : Kyprianou.Ch10.Time))) ∪
    T.image (fun t : ι => min (N : ℝ) (((t : Kyprianou.Ch10.Time) : ℝ) + δ (t : Kyprianou.Ch10.Time))) with hCdef
  set s : List ℝ := C.sort (· ≤ ·) with hsdef
  have hsort : s.SortedLT := by
    rw [hsdef]
    exact Finset.sortedLT_sort C
  have hmem : ∀ x : ℝ, x ∈ s ↔ x ∈ C := by
    intro x
    rw [hsdef]
    exact Finset.mem_sort (· ≤ ·)
  have hlen : s.length = C.card := by
    rw [hsdef, Finset.length_sort]
  have hC0 : (0 : ℝ) ∈ C := by
    rw [hCdef]
    simp
  have hCN : (N : ℝ) ∈ C := by
    rw [hCdef]
    simp
  have hCmem : ∀ x : ℝ, x ∈ C → 0 ≤ x ∧ x ≤ (N : ℝ) := by
    intro x hx
    rw [hCdef] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hx
    rcases hx with (((rfl | rfl) | hx) | hx) | hx
    · exact ⟨le_refl 0, by exact_mod_cast Nat.zero_le N⟩
    · exact ⟨by exact_mod_cast Nat.zero_le N, le_refl _⟩
    · obtain ⟨t, -, rfl⟩ := hx
      exact ⟨by positivity, t.2⟩
    · obtain ⟨t, -, rfl⟩ := hx
      constructor
      · exact le_max_left _ _
      · have h2 : ((t : Kyprianou.Ch10.Time) : ℝ) ≤ (N : ℝ) := t.2
        have h3 : ((t : Kyprianou.Ch10.Time) : ℝ) - δ (t : Kyprianou.Ch10.Time) ≤
            ((t : Kyprianou.Ch10.Time) : ℝ) := by
          have hpos := hδpos (t : Kyprianou.Ch10.Time)
          linarith
        exact max_le_iff.mpr ⟨by exact_mod_cast Nat.zero_le N, le_trans h3 h2⟩
    · obtain ⟨t, -, rfl⟩ := hx
      constructor
      · apply le_min (by exact_mod_cast Nat.zero_le N)
        have hpos := hδpos (t : Kyprianou.Ch10.Time)
        have h1 : (0 : ℝ) ≤ ((t : Kyprianou.Ch10.Time) : ℝ) := by positivity
        linarith
      · exact min_le_left _ _
  have hC_center : ∀ t : ι, t ∈ T → ((t : Kyprianou.Ch10.Time) : ℝ) ∈ C := by
    intro t htT
    rw [hCdef]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨t, htT, rfl⟩))
  have hC_lo : ∀ t : ι, t ∈ T →
      max 0 (((t : Kyprianou.Ch10.Time) : ℝ) - δ (t : Kyprianou.Ch10.Time)) ∈ C := by
    intro t htT
    rw [hCdef]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image]
    exact Or.inl (Or.inr ⟨t, htT, rfl⟩)
  have hC_hi : ∀ t : ι, t ∈ T →
      min (N : ℝ) (((t : Kyprianou.Ch10.Time) : ℝ) + δ (t : Kyprianou.Ch10.Time)) ∈ C := by
    intro t htT
    rw [hCdef]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image]
    exact Or.inr ⟨t, htT, rfl⟩
  have hpw : ∀ (i j : ℕ) (hij : i < j) (hi : i < s.length) (hj : j < s.length),
      s[i]'hi < s[j]'hj := by
    intro i j hij hi hj
    have h1 := List.sortedLT_iff_pairwise.mp hsort
    rw [List.pairwise_iff_getElem] at h1
    exact h1 i j hi hj hij
  have hle_of_le : ∀ {i j : ℕ}, i ≤ j → i < s.length → j < s.length →
      s.getD i 0 ≤ s.getD j 0 := by
    intro i j hij hi hj
    rcases eq_or_lt_of_le hij with h | h
    · subst h; exact le_refl _
    · have hlt := hpw i j h hi hj
      have e1 : s.getD i 0 = s[i]'hi := List.getD_eq_getElem _ _ hi
      have e2 : s.getD j 0 = s[j]'hj := List.getD_eq_getElem _ _ hj
      rw [e1, e2]
      exact le_of_lt hlt
  have hgetD_mem : ∀ {j : ℕ}, j < s.length → s.getD j 0 ∈ s := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  have hlenpos : 0 < s.length := by
    rw [hlen]
    apply Finset.card_pos.mpr
    exact ⟨0, hC0⟩
  have hfirst : s.getD 0 0 = 0 := by
    have h0s : (0 : ℝ) ∈ s := (hmem 0).mpr hC0
    rw [List.mem_iff_getElem] at h0s
    obtain ⟨k, hk, hka⟩ := h0s
    have hge : (0 : ℝ) ≤ s.getD 0 0 := (hCmem _ ((hmem _).mp (hgetD_mem (by omega : 0 < s.length)))).1
    have hle : s.getD 0 0 ≤ (0 : ℝ) := by
      have hle2 := hle_of_le (Nat.zero_le k) (by omega : 0 < s.length) hk
      rw [List.getD_eq_getElem _ _ hk] at hle2
      rw [hka] at hle2
      exact hle2
    exact le_antisymm hle hge
  have hlast : s.getD (s.length - 1) 0 = (N : ℝ) := by
    have hNs : (N : ℝ) ∈ s := (hmem _).mpr hCN
    rw [List.mem_iff_getElem] at hNs
    obtain ⟨k, hk, hka⟩ := hNs
    have hle : s.getD (s.length - 1) 0 ≤ (N : ℝ) :=
      (hCmem _ ((hmem _).mp (hgetD_mem (by omega : s.length - 1 < s.length)))).2
    have hge : (N : ℝ) ≤ s.getD (s.length - 1) 0 := by
      have hle2 := hle_of_le (by omega : k ≤ s.length - 1) hk
        (by omega : s.length - 1 < s.length)
      rw [List.getD_eq_getElem _ _ hk] at hle2
      rw [hka] at hle2
      exact hle2
    exact le_antisymm hle hge
  have hbound : ∀ j, j < s.length → 0 ≤ s.getD j 0 ∧ s.getD j 0 ≤ (N : ℝ) := by
    intro j hj
    exact hCmem _ ((hmem _).mp (hgetD_mem hj))
  have hlen2 : s.length ≥ 2 := by
    have h0s : (0 : ℝ) ∈ s := (hmem 0).mpr hC0
    have hNs : (N : ℝ) ∈ s := (hmem _).mpr hCN
    rw [List.mem_iff_getElem] at h0s hNs
    obtain ⟨k₀, hk₀, hka₀⟩ := h0s
    obtain ⟨k₁, hk₁, hka₁⟩ := hNs
    have hne : k₀ ≠ k₁ := by
      intro h
      subst h
      have hN0 : (0 : ℝ) ≠ (N : ℝ) := by
        have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        exact ne_of_lt this
      apply hN0
      rw [← hka₀, ← hka₁]
    omega
  refine ⟨s, hsort, hlen2, hfirst, hlast, hbound, ?_⟩
  intro j hj x y hx1 hx2 hy1 hy2
  have hj1 : j < s.length := by omega
  have hj2 : j + 1 < s.length := hj
  have hxb : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (N : ℝ) := by
    have hb1 := (hbound j hj1).1
    have hb2 := (hbound (j + 1) hj2).2
    constructor <;> linarith
  obtain ⟨t, htT, hxt⟩ := Set.mem_iUnion₂.mp (hT hxb)
  set τ : Kyprianou.Ch10.Time := (t : Kyprianou.Ch10.Time) with hτdef
  have hxt' : (τ : ℝ) - δ τ < (x : ℝ) ∧ (x : ℝ) < (τ : ℝ) + δ τ := hxt
  -- `y` lies in the same open interval `U τ` (else a clipped endpoint would
  -- be a cut point strictly between `s j` and `s (j+1)`).
  have hyU : (τ : ℝ) - δ τ < (y : ℝ) ∧ (y : ℝ) < (τ : ℝ) + δ τ := by
    by_contra hcon
    rw [not_and_or, not_lt] at hcon
    rcases hcon with hA | hB
    · have hc := hC_lo t htT
      have h1 : s.getD j 0 < max 0 ((τ : ℝ) - δ τ) := by
        apply lt_max_iff.mpr
        right
        linarith [hA, hy1]
      have h2 : max 0 ((τ : ℝ) - δ τ) < s.getD (j + 1) 0 := by
        apply max_lt_iff.mpr
        constructor
        · have hb1 := (hbound j hj1).1
          have hb2 := (hbound (j + 1) hj2).1
          linarith [hx1]
        · linarith [hxt'.1, hx2]
      exact not_mem_between_of_sorted hsdef hsort hc hj ⟨h1, h2⟩
    · have hc := hC_hi t htT
      have h1 : s.getD j 0 < min (N : ℝ) ((τ : ℝ) + δ τ) := by
        apply lt_min
        · have hb2 := (hbound (j + 1) hj2).2
          linarith [hx1]
        · linarith [hxt'.2, hx1]
      have h2 : min (N : ℝ) ((τ : ℝ) + δ τ) < s.getD (j + 1) 0 := by
        apply min_lt_iff.mpr
        right
        linarith [hB, hy2]
      exact not_mem_between_of_sorted hsdef hsort hc hj ⟨h1, h2⟩
  -- `x` and `y` lie on the same side of `τ` (the centre is a cut point).
  have hside : (τ : ℝ) ≤ s.getD j 0 ∨ s.getD (j + 1) 0 ≤ (τ : ℝ) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hc := hC_center t htT
    exact not_mem_between_of_sorted hsdef hsort hc hj ⟨h1, h2⟩
  rcases hside with hside | hside
  · -- both on the right of `τ`: near `cR τ`
    have hnx : massDist (g x) (cR τ) < η / 2 := by
      apply hR τ x
      · linarith [hside, hx1]
      · exact hxt'.2
    have hny : massDist (g y) (cR τ) < η / 2 := by
      apply hR τ y
      · linarith [hside, hy1]
      · exact hyU.2
    calc massDist (g x) (g y)
        ≤ massDist (g x) (cR τ) + massDist (cR τ) (g y) := massDist_triangle _ _ _
      _ < η / 2 + η / 2 := by
          have h2 : massDist (cR τ) (g y) < η / 2 := by
            rw [massDist_comm]; exact hny
          exact add_lt_add hnx h2
      _ = η := by ring
  · -- both on the left of `τ`: near `cL τ`
    have hnx : massDist (g x) (cL τ) < η / 2 := by
      apply hL τ x
      · linarith [hside, hx2]
      · exact hxt'.1
    have hny : massDist (g y) (cL τ) < η / 2 := by
      apply hL τ y
      · linarith [hside, hy2]
      · exact hyU.1
    calc massDist (g x) (g y)
        ≤ massDist (g x) (cL τ) + massDist (cL τ) (g y) := massDist_triangle _ _ _
      _ < η / 2 + η / 2 := by
          have h2 : massDist (cL τ) (g y) < η / 2 := by
            rw [massDist_comm]; exact hny
          exact add_lt_add hnx h2
      _ = η := by ring

/-- Monotonicity of `getD` along a strictly sorted list. -/
theorem getD_le_of_sortedLT {s : List ℝ} (hsort : s.SortedLT) {i j : ℕ}
    (hij : i ≤ j) (hi : i < s.length) (hj : j < s.length) :
    s.getD i 0 ≤ s.getD j 0 := by
  rcases eq_or_lt_of_le hij with h | h
  · subst h; exact le_refl _
  · have h1 := List.sortedLT_iff_pairwise.mp hsort
    rw [List.pairwise_iff_getElem] at h1
    have hlt := h1 i j hi hj h
    have e1 : s.getD i 0 = s[i]'hi := List.getD_eq_getElem _ _ hi
    have e2 : s.getD j 0 = s[j]'hj := List.getD_eq_getElem _ _ hj
    rw [e1, e2]
    exact le_of_lt hlt

/-- Closed-set limit argument (§8, left side): if all values on an open piece
are within `η` of `g q`, then the left limit at the right endpoint is too. -/
theorem near_leftLim_of_osc {g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    {η : ℝ} (hη : 0 ≤ η) {a b : ℝ}
    {q : Kyprianou.Ch10.Time} (hq1 : (a : ℝ) < (q : ℝ)) (hq2 : (q : ℝ) < (b : ℝ))
    (hosc : ∀ x : Kyprianou.Ch10.Time, (a : ℝ) < (x : ℝ) → (x : ℝ) < (b : ℝ) →
      massDist (g q) (g x) < η)
    {T : Kyprianou.Ch10.Time} (hT : (T : ℝ) = b) (hTpos : 0 < (T : ℝ))
    {L : Kyprianou.Ch10.Mass}
    (hL : Tendsto g (𝓝[Set.Iio T] T) (𝓝 L)) :
    massDist (g q) L ≤ η := by
  have hSclosed : IsClosed {y : Kyprianou.Ch10.Mass | massDist (g q) y ≤ η} := by
    have hset : {y : Kyprianou.Ch10.Mass | massDist (g q) y ≤ η} =
        Set.Icc (psi (phi (g q) - η)) (psi (phi (g q) + η)) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      exact massDist_le_iff hη
    rw [hset]
    exact isClosed_Icc
  haveI : NeBot (𝓝[Set.Iio T] T) :=
    nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast hTpos⟩
  apply hSclosed.mem_of_tendsto hL
  have hmem : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∈
      𝓝[Set.Iio T] T := by
    have hc : Continuous (fun s : Kyprianou.Ch10.Time => (s : ℝ)) :=
      continuous_subtype_val
    have hIoo : Set.Ioo a (b + 1) ∈ 𝓝 (T : ℝ) := by
      apply Ioo_mem_nhds
      · rw [hT]; exact lt_trans hq1 hq2
      · rw [hT]; linarith
    have h1 : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) + 1} ∈
        𝓝 T := hc.continuousAt hIoo
    have h2 : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) + 1} ∈
        𝓝[Set.Iio T] T :=
      mem_nhdsWithin_of_mem_nhds h1
    have h2' : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) + 1} ∩
        Set.Iio T ∈ 𝓝[Set.Iio T] T :=
      Filter.inter_mem h2 self_mem_nhdsWithin
    have heq : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) + 1} ∩
        Set.Iio T =
        {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio]
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩
        refine ⟨h1, ?_⟩
        rw [← hT]
        exact_mod_cast h3
      · intro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · linarith
        · have h2' : (s : ℝ) < (T : ℝ) := by rw [hT]; exact h2
          exact_mod_cast h2'
    rw [heq] at h2'
    exact h2'
  filter_upwards [hmem] with s hs
  have hs' : (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) := hs
  exact le_of_lt (hosc s hs'.1 hs'.2)

/-- Closed-set limit argument (§8, right side): if all values on an open piece
are within `η` of `g q`, then the value at the left endpoint is too. -/
theorem near_rightVal_of_osc {g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    {η : ℝ} (hη : 0 ≤ η) {a b : ℝ}
    {q : Kyprianou.Ch10.Time} (hq1 : (a : ℝ) < (q : ℝ)) (hq2 : (q : ℝ) < (b : ℝ))
    (hosc : ∀ x : Kyprianou.Ch10.Time, (a : ℝ) < (x : ℝ) → (x : ℝ) < (b : ℝ) →
      massDist (g q) (g x) < η)
    {T : Kyprianou.Ch10.Time} (hT : (T : ℝ) = a)
    (hR : Tendsto g (𝓝[Set.Ioi T] T) (𝓝 (g T))) :
    massDist (g q) (g T) ≤ η := by
  have hSclosed : IsClosed {y : Kyprianou.Ch10.Mass | massDist (g q) y ≤ η} := by
    have hset : {y : Kyprianou.Ch10.Mass | massDist (g q) y ≤ η} =
        Set.Icc (psi (phi (g q) - η)) (psi (phi (g q) + η)) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      exact massDist_le_iff hη
    rw [hset]
    exact isClosed_Icc
  apply hSclosed.mem_of_tendsto hR
  have hmem : {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∈
      𝓝[Set.Ioi T] T := by
    have hc : Continuous (fun s : Kyprianou.Ch10.Time => (s : ℝ)) :=
      continuous_subtype_val
    have hIoo : Set.Ioo (a - 1) b ∈ 𝓝 (T : ℝ) := by
      apply Ioo_mem_nhds
      · rw [hT]; linarith
      · rw [hT]; exact lt_trans hq1 hq2
    have h1 : {s : Kyprianou.Ch10.Time | (a : ℝ) - 1 < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∈
        𝓝 T := hc.continuousAt hIoo
    have h2 : {s : Kyprianou.Ch10.Time | (a : ℝ) - 1 < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∈
        𝓝[Set.Ioi T] T :=
      mem_nhdsWithin_of_mem_nhds h1
    have h2' : {s : Kyprianou.Ch10.Time | (a : ℝ) - 1 < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∩
        Set.Ioi T ∈ 𝓝[Set.Ioi T] T :=
      Filter.inter_mem h2 self_mem_nhdsWithin
    have heq : {s : Kyprianou.Ch10.Time | (a : ℝ) - 1 < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} ∩
        Set.Ioi T =
        {s : Kyprianou.Ch10.Time | (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ)} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi]
      constructor
      · intro ⟨⟨_, h2⟩, h3⟩
        refine ⟨?_, h2⟩
        rw [← hT]
        exact_mod_cast h3
      · intro ⟨h1, h2⟩
        refine ⟨⟨?_, h2⟩, ?_⟩
        · linarith
        · have h1' : (T : ℝ) < (s : ℝ) := by rw [hT]; exact h1
          exact_mod_cast h1'
    rw [heq] at h2'
    exact h2'
  filter_upwards [hmem] with s hs
  have hs' : (a : ℝ) < (s : ℝ) ∧ (s : ℝ) < (b : ℝ) := hs
  exact le_of_lt (hosc s hs'.1 hs'.2)

/-- Two-cluster piece from a threshold (§8): values left of `θ` are near the
left centre, values at/right of `θ` near the right centre; the rational
centres approximate them within `η`, and `3η < ε`. -/
theorem twoClusterPiece_of_threshold {a : ℚ≥0 → Kyprianou.Ch10.Mass}
    {g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass}
    (hga : ∀ q : ℚ≥0, g (q : Kyprianou.Ch10.Time) = a q)
    {r : ℕ → ℚ≥0} {j : ℕ} {ε η : ℝ} (hη : 0 < η) (h3η : 3 * η < ε)
    {θ : ℝ} {cL cR : Kyprianou.Ch10.Mass} {v₁ v₂ : ℚ≥0}
    (hv₁ : massDist (v₁ : Kyprianou.Ch10.Mass) cL < η)
    (hv₂ : massDist (v₂ : Kyprianou.Ch10.Mass) cR < η)
    (hleft : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → (q : ℝ) < θ →
      massDist (g (q : Kyprianou.Ch10.Time)) cL ≤ η)
    (hmid : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → (q : ℝ) = θ →
      massDist (g (q : Kyprianou.Ch10.Time)) cR ≤ η)
    (hright : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → θ < (q : ℝ) →
      massDist (g (q : Kyprianou.Ch10.Time)) cR ≤ η) :
    twoClusterPiece a r j v₁ v₂ ε := by
  have hnearL : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → (q : ℝ) < θ →
      massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε := by
    intro q hq1 hq2 hqθ
    calc massDist (a q) (v₁ : Kyprianou.Ch10.Mass)
        ≤ massDist (a q) cL + massDist cL (v₁ : Kyprianou.Ch10.Mass) :=
          massDist_triangle _ _ _
      _ < 2 * η + η := by
          have h1 : massDist (a q) cL ≤ 2 * η := by
            rw [← hga q]
            exact le_trans (hleft q hq1 hq2 hqθ) (by linarith)
          have h2 : massDist cL (v₁ : Kyprianou.Ch10.Mass) < η := by
            rw [massDist_comm]; exact hv₁
          exact add_lt_add_of_le_of_lt h1 h2
      _ ≤ ε := by linarith
  have hnearR : ∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → θ ≤ (q : ℝ) →
      massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε := by
    intro q hq1 hq2 hqθ
    rcases eq_or_lt_of_le hqθ with h | h
    · calc massDist (a q) (v₂ : Kyprianou.Ch10.Mass)
          ≤ massDist (a q) cR + massDist cR (v₂ : Kyprianou.Ch10.Mass) :=
            massDist_triangle _ _ _
        _ < 2 * η + η := by
            have h1 : massDist (a q) cR ≤ 2 * η := by
              rw [← hga q]
              exact le_trans (hmid q hq1 hq2 h.symm) (by linarith)
            have h2 : massDist cR (v₂ : Kyprianou.Ch10.Mass) < η := by
              rw [massDist_comm]; exact hv₂
            exact add_lt_add_of_le_of_lt h1 h2
        _ ≤ ε := by linarith
    · calc massDist (a q) (v₂ : Kyprianou.Ch10.Mass)
          ≤ massDist (a q) cR + massDist cR (v₂ : Kyprianou.Ch10.Mass) :=
            massDist_triangle _ _ _
        _ < 2 * η + η := by
            have h1 : massDist (a q) cR ≤ 2 * η := by
              rw [← hga q]
              exact le_trans (hright q hq1 hq2 h) (by linarith)
            have h2 : massDist cR (v₂ : Kyprianou.Ch10.Mass) < η := by
              rw [massDist_comm]; exact hv₂
            exact add_lt_add_of_le_of_lt h1 h2
        _ ≤ ε := by linarith
  constructor
  · intro q hq1 hq2
    rcases lt_trichotomy (q : ℝ) θ with h | h | h
    · exact Or.inl (hnearL q hq1 hq2 h)
    · exact Or.inr (hnearR q hq1 hq2 (le_of_eq h.symm))
    · exact Or.inr (hnearR q hq1 hq2 (le_of_lt h))
  · right
    intro q q' hq1 hq2 hq1' hq2' hlt ⟨_, hA1, _, hB2⟩
    have hqθ : θ ≤ (q : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have hnear := hnearL q hq1 hq2 hcon
      linarith
    have hq'θ : (q' : ℝ) ≤ θ := by
      by_contra hcon
      push_neg at hcon
      have hnear := hnearR q' hq1' hq2' (le_of_lt hcon)
      linarith
    have hqq' : (q : ℝ) < (q' : ℝ) := by exact_mod_cast hlt
    linarith

/-- §5. S ⇒ TC''' (§8): (C3) is right-continuity at rationals; (A) is the
regulated-partition lemma plus rational approximation of partition points
and centres, with the threshold argument at each real cut point. -/
theorem cadlagSkeleton_imp_tcTriplePrime (a : ℚ≥0 → Kyprianou.Ch10.Mass) :
    cadlagSkeleton a → tcTriplePrime a := by
  rintro ⟨g, hg, hga⟩
  constructor
  · -- (A) Two-clustering.
    intro N k hk
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨0, fun _ => 0, rfl, by norm_cast, ?_, ?_⟩
      · intro x hx y hy hxy
        have hx0 : x = 0 := Nat.eq_zero_of_le_zero (Set.mem_Iic.mp hx)
        have hy0 : y = 0 := Nat.eq_zero_of_le_zero (Set.mem_Iic.mp hy)
        subst hx0; subst hy0
        exact absurd hxy (lt_irrefl 0)
      · intro j hj
        omega
    · have hN : 0 < N := Nat.pos_of_ne_zero hN0
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      set η : ℝ := 1 / (8 * (k : ℝ)) with hηdef
      have hη : 0 < η := by rw [hηdef]; positivity
      have h3η : 3 * η < 1 / (k : ℝ) := by
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
        rw [hηdef, mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ))]
        have e : (1 / (k : ℝ)) * (8 * (k : ℝ)) = 8 := by
          rw [div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self hkne, mul_one]
        rw [e]
        norm_num
      obtain ⟨s, hsort, hlen2, hfirst, hlast, hbound, hosc⟩ :=
        regulated_partition hg hN hη
      set M := s.length - 1 with hMdef
      have hM1 : 1 ≤ M := by omega
      -- Rational partition points: `r j ∈ (s_{j-1}, s_j)` for `1 ≤ j ≤ M`.
      have hchoice : ∀ j : ℕ, ∃ q : ℚ≥0,
          (j = 0 → q = 0) ∧ (j = M + 1 → q = (N : ℚ≥0)) ∧
          (1 ≤ j → j ≤ M →
            (s.getD (j - 1) 0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (s.getD j 0 : ℝ)) := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          exact ⟨0, fun _ => rfl, fun h => absurd h (by omega),
            fun h1 _ => absurd h1 (by omega)⟩
        · by_cases hjM : j = M + 1
          · subst hjM
            exact ⟨(N : ℚ≥0), fun h => absurd h (by omega), fun _ => rfl,
              fun _ h2 => absurd h2 (by omega)⟩
          · by_cases hjle : j ≤ M
            · have hj1 : 1 ≤ j := by omega
              have hlt : (s.getD (j - 1) 0 : ℝ) < (s.getD j 0 : ℝ) := by
                have h1' := List.sortedLT_iff_pairwise.mp hsort
                rw [List.pairwise_iff_getElem] at h1'
                have hlt' := h1' (j - 1) j (by omega) (by omega) (by omega)
                have e1 : s.getD (j - 1) 0 = s[j - 1]'(by omega) :=
                  List.getD_eq_getElem _ _ (by omega)
                have e2 : s.getD j 0 = s[j]'(by omega) :=
                  List.getD_eq_getElem _ _ (by omega)
                rw [e1, e2]
                exact hlt'
              obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
              refine ⟨⟨r, by
                have h0 : (0 : ℝ) ≤ s.getD (j - 1) 0 := (hbound (j - 1) (by omega)).1
                exact_mod_cast (le_of_lt (lt_of_le_of_lt h0 hr1))⟩,
                fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ =>
                ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩⟩
            · exact ⟨0, fun h => absurd h (by omega), fun h => absurd h (by omega),
                fun _ h2 => absurd h2 (by omega)⟩
      choose r hr0 hrM hrI using hchoice
      have hmono : StrictMonoOn r (Set.Iic (M + 1)) := by
        intro i hi j hj hij
        have hi' : i ≤ M + 1 := Set.mem_Iic.mp hi
        have hj' : j ≤ M + 1 := Set.mem_Iic.mp hj
        have hlt : (r i : ℝ) < (r j : ℝ) := by
          by_cases hi0 : i = 0
          · subst hi0
            rw [hr0 0 rfl]
            have hj1 : 1 ≤ j := by omega
            by_cases hjM : j = M + 1
            · subst hjM
              rw [hrM (M + 1) rfl]
              have e0 : (((0 : ℚ≥0)) : ℝ) = 0 := by norm_cast
              have eN : (((N : ℚ≥0)) : ℝ) = (N : ℝ) := by norm_cast
              rw [e0, eN]
              exact_mod_cast hN
            · have h2 := (hrI j hj1 (by omega)).1
              have h0 : (0 : ℝ) ≤ s.getD (j - 1) 0 := (hbound (j - 1) (by omega)).1
              have e0 : (((0 : ℚ≥0)) : ℝ) = 0 := by norm_cast
              rw [e0]
              linarith
          · have hi1 : 1 ≤ i := by omega
            by_cases hjM : j = M + 1
            · subst hjM
              rw [hrM (M + 1) rfl]
              have h2 := (hrI i hi1 (by omega)).2
              have h3 : s.getD i 0 ≤ (N : ℝ) := (hbound i (by omega)).2
              have eN : (((N : ℚ≥0)) : ℝ) = (N : ℝ) := by norm_cast
              rw [eN]
              linarith
            · have h2 := (hrI i hi1 (by omega)).2
              have h3 := (hrI j (by omega) (by omega)).1
              have h4 : s.getD i 0 ≤ s.getD (j - 1) 0 := by
                apply getD_le_of_sortedLT hsort (by omega) (by omega) (by omega)
              linarith
        exact_mod_cast hlt
      refine ⟨M + 1, r, hr0 0 rfl, hrM (M + 1) rfl, hmono, ?_⟩
      intro j hj
      -- Piece `j`: threshold at `s_j` (left limit / value), or `θ = 0` / `θ = N`
      -- at the ends.
      by_cases hj0 : j = 0
      · -- Piece 0: `[0, r 1]`, both centres near `g 0`.
        subst hj0
        obtain ⟨v, hv⟩ := exists_rat_massDist_lt (g 0) hη
        refine ⟨v, v, ?_⟩
        apply twoClusterPiece_of_threshold (g := g) hga hη h3η (θ := (0 : ℝ))
          (cL := g 0) (cR := g 0) hv hv
        · intro q _ _ hcon
          exfalso
          have h0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
          linarith
        · intro q hq1 hq2 hqθ
          have hqT : (q : Kyprianou.Ch10.Time) = 0 := by
            apply Subtype.ext
            show (q : ℝ) = 0
            exact hqθ
          rw [hqT]
          have h0 : massDist (g 0) (g 0) = 0 := massDist_eq_zero.mpr rfl
          rw [h0]
          exact hη.le
        · intro q hq1 hq2 hqθ
          have hq1' : (s.getD 0 0 : ℝ) < (q : ℝ) := by
            rw [hfirst]
            exact hqθ
          have hq2' : (q : ℝ) < (s.getD 1 0 : ℝ) := by
            have h2 := (hrI 1 (by omega) hM1).2
            have hle : (q : ℝ) ≤ (r 1 : ℝ) := by exact_mod_cast hq2
            linarith
          have hR : Tendsto g (𝓝[Set.Ioi (0 : Kyprianou.Ch10.Time)] 0) (𝓝 (g 0)) :=
            (hg 0).1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
          exact near_rightVal_of_osc hη.le hq1' hq2'
            (fun x hx1 hx2 => hosc 0 (by omega) q x hq1' hq2' hx1 hx2)
            (by rw [hfirst]; rfl : (((0 : Kyprianou.Ch10.Time)) : ℝ) = s.getD 0 0) hR
      · by_cases hjM : j = M
        · -- Last piece `[r M, N]`: threshold `θ = N`, centres `g(s_{M-1})`, `g(N)`.
          subst hjM
          set Tlm : Kyprianou.Ch10.Time := ⟨s.getD (M - 1) 0, (hbound (M - 1) (by omega)).1⟩ with hTlmdef
          set TN : Kyprianou.Ch10.Time := ⟨(N : ℝ), by exact_mod_cast Nat.zero_le N⟩ with hTNdef
          obtain ⟨v₁, hv₁⟩ := exists_rat_massDist_lt (g Tlm) hη
          obtain ⟨v₂, hv₂⟩ := exists_rat_massDist_lt (g TN) hη
          refine ⟨v₁, v₂, ?_⟩
          apply twoClusterPiece_of_threshold (g := g) hga hη h3η (θ := (N : ℝ))
            (cL := g Tlm) (cR := g TN) hv₁ hv₂
          · intro q hq1 hq2 hqθ
            have hq1' : (s.getD (M - 1) 0 : ℝ) < (q : ℝ) := by
              have h2 := (hrI M (by omega) (le_refl M)).1
              have hle : (r M : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              linarith
            have hq2' : (q : ℝ) < (s.getD (M - 1 + 1) 0 : ℝ) := by
              have hEq : M - 1 + 1 = M := by omega
              rw [hEq, show s.getD M 0 = (N : ℝ) from hlast]
              exact hqθ
            have hR : Tendsto g (𝓝[Set.Ioi Tlm] Tlm) (𝓝 (g Tlm)) :=
              (hg Tlm).1.mono_left (nhdsWithin_mono Tlm Set.Ioi_subset_Ici_self)
            exact near_rightVal_of_osc hη.le hq1' hq2'
              (fun x hx1 hx2 => hosc (M - 1) (by omega) q x hq1' hq2' hx1 hx2) rfl hR
          · intro q hq1 hq2 hqθ
            have hqT : (q : Kyprianou.Ch10.Time) = TN := by
              apply Subtype.ext
              show (q : ℝ) = (N : ℝ)
              exact hqθ
            rw [hqT]
            have h0 : massDist (g TN) (g TN) = 0 := massDist_eq_zero.mpr rfl
            rw [h0]
            exact hη.le
          · intro q hq1 hq2 hqθ
            exfalso
            have hle : (q : ℝ) ≤ (N : ℝ) := by
              have h2 : q ≤ r (M + 1) := hq2
              rw [hrM (M + 1) rfl] at h2
              exact_mod_cast h2
            linarith
        · -- Middle piece `[r j, r (j+1)]`, `1 ≤ j ≤ M - 1`: threshold `s_j`.
          have hj1 : 1 ≤ j := by omega
          have hjM1 : j ≤ M - 1 := by omega
          set Tj : Kyprianou.Ch10.Time := ⟨s.getD j 0, (hbound j (by omega)).1⟩ with hTjdef
          obtain ⟨Lj, hLj⟩ := (hg Tj).2
          obtain ⟨v₁, hv₁⟩ := exists_rat_massDist_lt Lj hη
          obtain ⟨v₂, hv₂⟩ := exists_rat_massDist_lt (g Tj) hη
          refine ⟨v₁, v₂, ?_⟩
          apply twoClusterPiece_of_threshold (g := g) hga hη h3η (θ := s.getD j 0)
            (cL := Lj) (cR := g Tj) hv₁ hv₂
          · intro q hq1 hq2 hqθ
            have hq1' : (s.getD (j - 1) 0 : ℝ) < (q : ℝ) := by
              have h2 := (hrI j hj1 (by omega)).1
              have hle : (r j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              linarith
            have hq2' : (q : ℝ) < (s.getD (j - 1 + 1) 0 : ℝ) := by
              have hEq : j - 1 + 1 = j := by omega
              rw [hEq]
              exact hqθ
            have hTjpos : (0 : ℝ) < (Tj : ℝ) := by
              show (0 : ℝ) < s.getD j 0
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
              exact lt_of_le_of_lt hq0 hqθ
            exact near_leftLim_of_osc hη.le hq1' hq2'
              (fun x hx1 hx2 => hosc (j - 1) (by omega) q x hq1' hq2' hx1 hx2)
              (by rw [show j - 1 + 1 = j from by omega, hTjdef]; rfl) hTjpos hLj
          · intro q hq1 hq2 hqθ
            have hqT : (q : Kyprianou.Ch10.Time) = Tj := by
              apply Subtype.ext
              show (q : ℝ) = s.getD j 0
              exact hqθ
            rw [hqT]
            have h0 : massDist (g Tj) (g Tj) = 0 := massDist_eq_zero.mpr rfl
            rw [h0]
            exact hη.le
          · intro q hq1 hq2 hqθ
            have hq1' : (s.getD j 0 : ℝ) < (q : ℝ) := hqθ
            have hq2' : (q : ℝ) < (s.getD (j + 1) 0 : ℝ) := by
              have h2 := (hrI (j + 1) (by omega) (by omega)).2
              have hle : (q : ℝ) ≤ (r (j + 1) : ℝ) := by exact_mod_cast hq2
              linarith
            have hR : Tendsto g (𝓝[Set.Ioi Tj] Tj) (𝓝 (g Tj)) :=
              (hg Tj).1.mono_left (nhdsWithin_mono Tj Set.Ioi_subset_Ici_self)
            exact near_rightVal_of_osc hη.le hq1' hq2'
              (fun x hx1 hx2 => hosc j (by omega) q x hq1' hq2' hx1 hx2) rfl hR
  · -- (C3) Rational right-continuity.
    intro q₀ k hk
    have hcont : Tendsto g (𝓝[Set.Ici (q₀ : Kyprianou.Ch10.Time)] (q₀ : Kyprianou.Ch10.Time))
        (𝓝 (g (q₀ : Kyprianou.Ch10.Time))) := (hg (q₀ : Kyprianou.Ch10.Time)).1
    obtain ⟨δ, hδ, hδ'⟩ := (tendsto_nhdsWithin_Ici_iff_massDist.mp hcont)
      (1 / (k : ℝ)) (by positivity)
    obtain ⟨δq, hδq0, hδq1⟩ : ∃ δq : ℚ, 0 < (δq : ℝ) ∧ (δq : ℝ) < δ :=
      exists_rat_btwn (by linarith : (0 : ℝ) < δ)
    refine ⟨δq, by exact_mod_cast hδq0, ?_⟩
    intro q hq1 hq2
    have hcoeq : (((q₀ : Kyprianou.Ch10.Time)) : ℝ) = (q₀ : ℝ) := by norm_cast
    have hcoeq' : (((q : Kyprianou.Ch10.Time)) : ℝ) = (q : ℝ) := by norm_cast
    have hm := hδ' (q : Kyprianou.Ch10.Time)
      (by rw [hcoeq, hcoeq']; exact_mod_cast le_of_lt hq1)
      (by
        rw [hcoeq, hcoeq']
        have h1 : ((q : ℚ≥0) : ℝ) < (q₀ : ℝ) + (δq : ℝ) := by
          have h2 : ((q : ℚ≥0) : ℚ) < (q₀ : ℚ) + δq := hq2
          exact_mod_cast h2
        linarith [hδq1])
    rwa [hga q, hga q₀] at hm

end Kyprianou.Ch10.Draft

/-- The published node (statement must match the platform theorem). -/
theorem solution :
    (∀ a : ℚ≥0 → Kyprianou.Ch10.Mass,
      Kyprianou.Ch10.Draft.tcTriplePrime a ↔ Kyprianou.Ch10.Draft.cadlagSkeleton a) ∧
    MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | Kyprianou.Ch10.Draft.cadlagSkeleton a} := by
  constructor
  · intro a
    exact ⟨tcTriplePrime_imp_cadlagSkeleton a, cadlagSkeleton_imp_tcTriplePrime a⟩
  · have hset : {a : ℚ≥0 → Kyprianou.Ch10.Mass | Kyprianou.Ch10.Draft.cadlagSkeleton a}
        = {a : ℚ≥0 → Kyprianou.Ch10.Mass | Kyprianou.Ch10.Draft.tcTriplePrime a} := by
      ext a
      exact ⟨fun h => (cadlagSkeleton_imp_tcTriplePrime a) h,
             fun h => (tcTriplePrime_imp_cadlagSkeleton a) h⟩
    rw [hset]
    exact Kyprianou.Ch10.Draft.measurableSet_tcTriplePrime
