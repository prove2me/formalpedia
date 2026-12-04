-- Prove2me | solution 1 for PrivBayesTest.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:09:09.687609+00:00
-- url     : https://prove2.me/submissions/1c9353db-e19f-4bff-a98f-d274621fe600

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_68.hex_dc.Def_PrivBayesTest_klTvValue
import Definitions.hex_8c.hex_80.Def_PrivBayesTest_dualObj
import Definitions.hex_4f.hex_1e.Def_PrivBayesTest_clipLLR

section
set_option autoImplicit false

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.Dual

open FoundationsRL.DECLower

variable {X : Type*} [MeasurableSpace X]

/-! ### bounded functions -/

lemma integrable_bdd (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

lemma integrable_exp_bdd (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M) : Integrable (fun x => Real.exp (f x)) μ := by
  refine integrable_bdd μ _ (Real.measurable_exp.comp hf) (Real.exp M) fun x => ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans (hM x)

/-! ### Gibbs inequality -/

lemma gibbs (R P : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (h : klDiv R P ≠ ⊤) :
    klDiv R (P.tilted g) ≠ ⊤ ∧
    (klDiv R P).toReal = (klDiv R (P.tilted g)).toReal + (∫ x, g x ∂(R))
      - Real.log (∫ x, Real.exp (g x) ∂P) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp h
  have hexp := integrable_exp_bdd P g hg M hM
  have hgR := integrable_bdd R g hg M hM
  have : IsProbabilityMeasure (P.tilted g) := isProbabilityMeasure_tilted hexp
  have hac' : R ≪ P.tilted g := hac.trans (absolutelyContinuous_tilted hexp)
  have hint' := integrable_llr_tilted_right hac hgR hint hexp
  refine ⟨klDiv_ne_top hac' hint', ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), toReal_klDiv_of_measure_eq hac' (by simp),
    integral_llr_tilted_right hac hgR hexp hint]
  ring

lemma klDiv_tilted_ne_top (P : Measure X) [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    klDiv (P.tilted g) P ≠ ⊤ := by
  have hexp := integrable_exp_bdd P g hg M hM
  have : IsProbabilityMeasure (P.tilted g) := isProbabilityMeasure_tilted hexp
  have h0 : Integrable (llr P P) P := by
    rw [integrable_congr (llr_self P)]; exact integrable_zero _ _ _
  have hgP := integrable_bdd P g hg M hM
  refine klDiv_ne_top (tilted_absolutelyContinuous P g) ?_
  have h1 := integrable_llr_tilted_left (μ := P) (ν := P) (f := g)
    Measure.AbsolutelyContinuous.rfl hgP h0 hexp hg.aemeasurable
  rw [integrable_tilted_iff]
  · have hb : ∀ᵐ x ∂P, llr (P.tilted g) P x
        = g x - Real.log (∫ z, Real.exp (g z) ∂P) := by
      filter_upwards [llr_tilted_left (μ := P) (ν := P) (f := g)
        Measure.AbsolutelyContinuous.rfl hexp hg.aemeasurable, llr_self P] with x hx h2
      rw [hx, h2]; simp
    have : Integrable (fun x => Real.exp (g x) • (g x - Real.log (∫ z, Real.exp (g z) ∂P))) P := by
      refine integrable_bdd P _ ((Real.measurable_exp.comp hg).smul (hg.sub_const _))
        (Real.exp M * (M + |Real.log (∫ z, Real.exp (g z) ∂P)|)) fun x => ?_
      rw [smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hM x))) ?_ (abs_nonneg _)
        (Real.exp_pos _).le
      exact (abs_sub _ _).trans (by linarith [hM x])
    refine this.congr ?_
    filter_upwards [hb] with x hx
    rw [hx]
  · exact hexp

/-! ### total variation through densities -/

noncomputable def dens (R μ : Measure X) (x : X) : ℝ := (R.rnDeriv μ x).toReal

lemma measurable_dens (R μ : Measure X) : Measurable (dens R μ) :=
  (Measure.measurable_rnDeriv R μ).ennreal_toReal

lemma dens_nonneg (R μ : Measure X) (x : X) : 0 ≤ dens R μ x := ENNReal.toReal_nonneg

lemma integrable_dens (R μ : Measure X) [IsFiniteMeasure R] : Integrable (dens R μ) μ :=
  Measure.integrable_toReal_rnDeriv

lemma integral_dens_mul (R μ : Measure X) [IsFiniteMeasure R] [SigmaFinite μ] (h : R ≪ μ)
    (ψ : X → ℝ) : ∫ x, dens R μ x * ψ x ∂μ = ∫ x, ψ x ∂(R) := by
  have := integral_rnDeriv_smul (μ := R) (ν := μ) h (f := ψ)
  simpa [dens, smul_eq_mul] using this

lemma bdd_tv (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    BddAbove (Set.range fun s : {s : Set X // MeasurableSet s} =>
      |(R s.1).toReal - (S s.1).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : (R s.1).toReal ≤ 1 := measureReal_le_one
  have h2 : (S s.1).toReal ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ (R s.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (S s.1).toReal := ENNReal.toReal_nonneg
  simp only
  rw [abs_le]; constructor <;> linarith

lemma le_tv (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] (s : Set X)
    (hs : MeasurableSet s) : |(R s).toReal - (S s).toReal| ≤ tvDist R S :=
  le_ciSup (bdd_tv R S) ⟨s, hs⟩

lemma tv_nonneg (R S : Measure X) : 0 ≤ tvDist R S :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma two_tv (R S μ : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] [SigmaFinite μ]
    (hR : R ≪ μ) (hS : S ≪ μ) :
    2 * tvDist R S = ∫ x, |dens R μ x - dens S μ x| ∂μ := by
  have hr := integrable_dens R μ
  have hs := integrable_dens S μ
  have hd : Integrable (fun x => dens R μ x - dens S μ x) μ := hr.sub hs
  have hd' : Integrable (fun x => |dens R μ x - dens S μ x|) μ := hd.abs
  have hset : ∀ A : Set X, MeasurableSet A →
      (R A).toReal - (S A).toReal = ∫ x in A, (dens R μ x - dens S μ x) ∂μ := by
    intro A _
    rw [integral_sub hr.integrableOn hs.integrableOn]
    unfold dens
    rw [Measure.setIntegral_toReal_rnDeriv hR, Measure.setIntegral_toReal_rnDeriv hS]
    rfl
  have h0 : ∫ x, (dens R μ x - dens S μ x) ∂μ = 0 := by
    have := hset Set.univ MeasurableSet.univ
    rw [setIntegral_univ] at this
    rw [← this]; simp
  have hpos : ∫ x, |dens R μ x - dens S μ x| ∂μ
      = 2 * ∫ x, max (dens R μ x - dens S μ x) 0 ∂μ := by
    have e : (fun x => |dens R μ x - dens S μ x|)
        = fun x => 2 * max (dens R μ x - dens S μ x) 0 - (dens R μ x - dens S μ x) := by
      funext x
      rcases le_total (dens R μ x - dens S μ x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    rw [e, integral_sub (hd.pos_part.const_mul 2) hd, h0, integral_const_mul, sub_zero]
  rw [hpos]
  congr 1
  have hup : ∀ A : Set X, MeasurableSet A →
      (R A).toReal - (S A).toReal ≤ ∫ x, max (dens R μ x - dens S μ x) 0 ∂μ := by
    intro A hA
    rw [hset A hA]
    calc ∫ x in A, (dens R μ x - dens S μ x) ∂μ
        ≤ ∫ x in A, max (dens R μ x - dens S μ x) 0 ∂μ :=
          integral_mono hd.integrableOn hd.pos_part.integrableOn fun x => le_max_left _ _
      _ ≤ _ := setIntegral_le_integral hd.pos_part (ae_of_all _ fun x => le_max_right _ _)
  apply le_antisymm
  · have : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    refine ciSup_le fun s => ?_
    rw [abs_le]
    refine ⟨?_, hup s.1 s.2⟩
    have h1 := hup s.1ᶜ s.2.compl
    have h2 : (R s.1ᶜ).toReal = 1 - (R s.1).toReal := probReal_compl_eq_one_sub s.2
    have h3 : (S s.1ᶜ).toReal = 1 - (S s.1).toReal := probReal_compl_eq_one_sub s.2
    linarith
  · have hA : MeasurableSet {x | dens S μ x < dens R μ x} :=
      measurableSet_lt (measurable_dens S μ) (measurable_dens R μ)
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (le_tv R S _ hA))
    rw [hset _ hA, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : dens S μ x < dens R μ x
    · have hm : x ∈ {x | dens S μ x < dens R μ x} := h
      simp only [Set.indicator_of_mem hm]
      exact max_eq_left (by linarith)
    · have hm : x ∉ {x | dens S μ x < dens R μ x} := h
      simp only [Set.indicator_of_notMem hm]
      exact max_eq_right (by linarith [not_lt.1 h])

/-- the TV gap as an integral of a nonnegative function -/
lemma tv_gap (R S μ : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] [SigmaFinite μ]
    (hR : R ≪ μ) (hS : S ≪ μ) (c : ℝ) (ψ : X → ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c) :
    Integrable (fun x => c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) μ ∧
    (∀ x, 0 ≤ c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) ∧
    2 * c * tvDist R S - ((∫ x, ψ x ∂(R)) - ∫ x, ψ x ∂S)
      = ∫ x, (c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) ∂μ := by
  have hr := integrable_dens R μ
  have hs := integrable_dens S μ
  have hd : Integrable (fun x => dens R μ x - dens S μ x) μ := hr.sub hs
  have h1 : Integrable (fun x => c * |dens R μ x - dens S μ x|) μ := hd.abs.const_mul c
  have h2 : ∀ (T : Measure X) [IsProbabilityMeasure T],
      Integrable (fun x => dens T μ x * ψ x) μ := by
    intro T _
    exact (integrable_dens T μ).mul_bdd hψ.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have h3 : Integrable (fun x => ψ x * (dens R μ x - dens S μ x)) μ := by
    refine ((h2 R).sub (h2 S)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨h1.sub h3, fun x => ?_, ?_⟩
  · have : ψ x * (dens R μ x - dens S μ x) ≤ c * |dens R μ x - dens S μ x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
    linarith
  · rw [integral_sub h1 h3, integral_const_mul, ← two_tv R S μ hR hS,
      ← integral_dens_mul R μ hR ψ, ← integral_dens_mul S μ hS ψ, ← integral_sub (h2 R) (h2 S)]
    have : ∫ x, ψ x * (dens R μ x - dens S μ x) ∂μ
        = ∫ x, (dens R μ x * ψ x - dens S μ x * ψ x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [this]; ring

/-! ### the dual functional on bounded functions -/

noncomputable def AA (P : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ := ∫ x, Real.exp (-φ x / α) ∂P
noncomputable def BB (Q : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ := ∫ x, Real.exp (φ x / (1 - α)) ∂Q
noncomputable def GG (P Q : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ :=
  -α * Real.log (AA P α φ) - (1 - α) * Real.log (BB Q α φ)
noncomputable def Rm (P : Measure X) (α : ℝ) (φ : X → ℝ) : Measure X :=
  P.tilted (fun x => -φ x / α)
noncomputable def Sm (Q : Measure X) (α : ℝ) (φ : X → ℝ) : Measure X :=
  Q.tilted (fun x => φ x / (1 - α))

lemma abs_neg_div (α c : ℝ) (hα : 0 < α) (φ : X → ℝ) (hb : ∀ x, |φ x| ≤ c) (x : X) :
    |-φ x / α| ≤ c / α := by
  rw [abs_div, abs_neg, abs_of_pos hα]
  exact div_le_div_of_nonneg_right (hb x) hα.le

lemma abs_pos_div (α c : ℝ) (hα : 0 < α) (φ : X → ℝ) (hb : ∀ x, |φ x| ≤ c) (x : X) :
    |φ x / α| ≤ c / α := by
  rw [abs_div, abs_of_pos hα]
  exact div_le_div_of_nonneg_right (hb x) hα.le

section
variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α c : ℝ)
  (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ c)
include hα hφ hb

omit [IsProbabilityMeasure Q] in
lemma intA : Integrable (fun x => Real.exp (-φ x / α)) P :=
  integrable_exp_bdd P _ (hφ.neg.div_const _) (c / α) (abs_neg_div α c hα.1 φ hb)

omit [IsProbabilityMeasure P] in
lemma intB : Integrable (fun x => Real.exp (φ x / (1 - α))) Q :=
  integrable_exp_bdd Q _ (hφ.div_const _) (c / (1 - α))
    (abs_pos_div (1 - α) c (by linarith [hα.2]) φ hb)

omit [IsProbabilityMeasure Q] in
lemma AA_pos : 0 < AA P α φ := integral_exp_pos (intA P α c hα φ hφ hb)

omit [IsProbabilityMeasure P] in
lemma BB_pos : 0 < BB Q α φ := integral_exp_pos (intB Q α c hα φ hφ hb)

omit [IsProbabilityMeasure Q] in
lemma Rm_prob : IsProbabilityMeasure (Rm P α φ) :=
  isProbabilityMeasure_tilted (intA P α c hα φ hφ hb)

omit [IsProbabilityMeasure P] in
lemma Sm_prob : IsProbabilityMeasure (Sm Q α φ) :=
  isProbabilityMeasure_tilted (intB Q α c hα φ hφ hb)

omit [IsProbabilityMeasure Q] in
lemma Rm_kl_ne_top : klDiv (Rm P α φ) P ≠ ⊤ :=
  klDiv_tilted_ne_top P _ (hφ.neg.div_const _) (c / α) (abs_neg_div α c hα.1 φ hb)

omit [IsProbabilityMeasure P] in
lemma Sm_kl_ne_top : klDiv (Sm Q α φ) Q ≠ ⊤ :=
  klDiv_tilted_ne_top Q _ (hφ.div_const _) (c / (1 - α))
    (abs_pos_div (1 - α) c (by linarith [hα.2]) φ hb)

lemma dualObj_eq : dualObj P Q α φ = ((GG P Q α φ : ℝ) : EReal) := by
  have h1 := intA P α c hα φ hφ hb
  have h2 := intB Q α c hα φ hφ hb
  unfold dualObj
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos h1),
    ENNReal.log_ofReal_of_pos (integral_exp_pos h2)]
  unfold GG AA BB
  rfl

/-- the basic identity -/
lemma identity (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal + 2 * c * tvDist R S
      = GG P Q α φ + α * (klDiv R (Rm P α φ)).toReal + (1 - α) * (klDiv S (Sm Q α φ)).toReal
        + (2 * c * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have g1 := (gibbs R P (fun x => -φ x / α) (hφ.neg.div_const α) (c / α) (abs_neg_div α c hα.1 φ hb) hR).2
  have g2 := (gibbs S Q _ (hφ.div_const (1 - α)) (c / (1 - α))
    (abs_pos_div (1 - α) c h1α φ hb) hS).2
  have e1 : ∫ x, -φ x / α ∂(R) = -(∫ x, φ x ∂(R)) / α := by
    rw [integral_div, integral_neg]
  have e2 : ∫ x, φ x / (1 - α) ∂S = (∫ x, φ x ∂S) / (1 - α) := integral_div _ _
  rw [g1, g2, e1, e2]
  unfold GG AA BB Rm Sm
  have := hα.1.ne'
  have := h1α.ne'
  field_simp
  ring

end

lemma alphaTilde_nonneg (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ alphaTilde α :=
  le_min hα.1 (by linarith [hα.2])

lemma klTvObj_eq (ε : ℝ) (hε : 0 ≤ ε) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    klTvObj ε P Q α R S = ENNReal.ofReal (α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + alphaTilde α * ε * tvDist R S) := by
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  have h2 : 0 ≤ alphaTilde α * ε * tvDist R S :=
    mul_nonneg (mul_nonneg (alphaTilde_nonneg α hα) hε) (tv_nonneg _ _)
  unfold klTvObj
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg)) h2,
    ENNReal.ofReal_add (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hα.1, ENNReal.ofReal_mul h1, ENNReal.ofReal_toReal hR,
    ENNReal.ofReal_toReal hS]

lemma klTvObj_toReal (ε : ℝ) (hε : 0 ≤ ε) (P Q R S : Measure X) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    (klTvObj ε P Q α R S).toReal = α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + alphaTilde α * ε * tvDist R S := by
  rw [klTvObj_eq ε hε P Q R S α hα hR hS, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  exact add_nonneg (add_nonneg (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg))
    (mul_nonneg (mul_nonneg (alphaTilde_nonneg α hα) hε) (tv_nonneg _ _))

lemma klTvObj_top (ε : ℝ) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : klDiv R P = ⊤ ∨ klDiv S Q = ⊤) : klTvObj ε P Q α R S = ⊤ := by
  have h1 : ENNReal.ofReal α ≠ 0 := by simpa using hα.1
  have h2 : ENNReal.ofReal (1 - α) ≠ 0 := by simpa using hα.2
  unfold klTvObj
  rcases h with h | h
  · rw [h, ENNReal.mul_top h1, top_add, top_add]
  · rw [h, ENNReal.mul_top h2, add_top, top_add]

lemma kl_ne_top_of_obj (ε : ℝ) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : klTvObj ε P Q α R S ≠ ⊤) : klDiv R P ≠ ⊤ ∧ klDiv S Q ≠ ⊤ :=
  ⟨fun h' => h (klTvObj_top ε P Q R S α hα (Or.inl h')),
   fun h' => h (klTvObj_top ε P Q R S α hα (Or.inr h'))⟩

noncomputable def cc (ε α : ℝ) : ℝ := alphaTilde α * ε / 2

lemma two_cc (ε α : ℝ) : 2 * cc ε α = alphaTilde α * ε := by unfold cc; ring

lemma cc_pos (ε α : ℝ) (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < cc ε α := by
  have : 0 < alphaTilde α := lt_min hα.1 (by linarith [hα.2])
  unfold cc; positivity

/-- weak duality -/
lemma weak (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) (R S : Measure X) [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] :
    ENNReal.ofReal (GG P Q α φ) ≤ klTvObj ε P Q α R S := by
  by_cases h : klTvObj ε P Q α R S = ⊤
  · rw [h]; exact le_top
  obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q R S α hα h
  rw [klTvObj_eq ε hε.le P Q R S α (Set.Ioo_subset_Icc_self hα) hR hS]
  apply ENNReal.ofReal_le_ofReal
  have hid := identity P Q α (cc ε α) hα φ hφ hb R S hR hS
  have hg := tv_gap R S (R + S) (Measure.AbsolutelyContinuous.rfl.add_right S)
    (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right R) (cc ε α) φ hφ hb
  have hg0 := integral_nonneg_of_ae (μ := R + S) (ae_of_all _ hg.2.1)
  rw [← hg.2.2] at hg0
  have h1 : 0 ≤ α * (klDiv R (Rm P α φ)).toReal :=
    mul_nonneg hα.1.le ENNReal.toReal_nonneg
  have h2 : 0 ≤ (1 - α) * (klDiv S (Sm Q α φ)).toReal :=
    mul_nonneg (by linarith [hα.2]) ENNReal.toReal_nonneg
  rw [← two_cc ε α]
  linarith

lemma weak_inf (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) :
    ENNReal.ofReal (GG P Q α φ) ≤ klTvInf ε P Q α :=
  le_iInf fun R => le_iInf fun S => weak ε hε P Q α hα φ hφ hb R S

lemma klTvInf_le (ε : ℝ) (P Q : Measure X) (α : ℝ) (R S : Measure X) (hR : IsProbabilityMeasure R)
    (hS : IsProbabilityMeasure S) : klTvInf ε P Q α ≤ klTvObj ε P Q α R S :=
  iInf_le_of_le ⟨R, hR⟩ (iInf_le_of_le ⟨S, hS⟩ le_rfl)

/-! ### the self-consistent clipped log-likelihood ratio -/

noncomputable def LL (P Q : Measure X) (x : X) : EReal :=
  ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)

noncomputable def Phi (c β t : ℝ) (L : EReal) : ℝ :=
  β * (min ((c / β - t : ℝ) : EReal) (max ((-c / β - t : ℝ) : EReal) L)).toReal + β * t

noncomputable def phi (ε : ℝ) (P Q : Measure X) (α t : ℝ) (x : X) : ℝ :=
  Phi (cc ε α) (α * (1 - α)) t (LL P Q x)

lemma phi_eq_clip (ε : ℝ) (P Q : Measure X) (α t : ℝ) (x : X) :
    phi ε P Q α t x = α * (1 - α) * (clipLLR P Q (-(cc ε α) / (α * (1 - α)) - t)
      (cc ε α / (α * (1 - α)) - t) x + t) := by
  rw [mul_add]; rfl

lemma Phi_top (c β t : ℝ) (hβ : β ≠ 0) : Phi c β t ⊤ = c := by
  unfold Phi
  rw [max_eq_right le_top, min_eq_left le_top, EReal.toReal_coe]
  field_simp
  ring

lemma Phi_bot (c β t : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) : Phi c β t ⊥ = -c := by
  unfold Phi
  have h : (-c / β - t) ≤ c / β - t := by
    have : -c / β ≤ c / β := div_le_div_of_nonneg_right (by linarith) hβ.le
    linarith
  rw [max_eq_left bot_le, min_eq_right (EReal.coe_le_coe_iff.2 h), EReal.toReal_coe]
  have := hβ.ne'
  field_simp
  ring

lemma Phi_coe (c β t l : ℝ) (hβ : 0 < β) : Phi c β t (l : EReal) = min c (max (-c) (β * (l + t))) := by
  unfold Phi
  rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
    EReal.toReal_coe]
  have e1 : β * (c / β - t) = c - β * t := by field_simp
  have e2 : β * (-c / β - t) = -c - β * t := by field_simp
  rw [mul_min_of_nonneg _ _ hβ.le, mul_max_of_nonneg _ _ hβ.le, e1, e2, ← min_add_add_right,
    ← max_add_add_right]
  congr 1
  · ring
  · congr 1 <;> ring

lemma abs_Phi (c β t : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) (L : EReal) : |Phi c β t L| ≤ c := by
  induction L using EReal.rec with
  | bot => rw [Phi_bot c β t hc hβ, abs_neg, abs_of_nonneg hc]
  | coe l =>
    rw [Phi_coe c β t l hβ, abs_le]
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  | top => rw [Phi_top c β t hβ.ne', abs_of_nonneg hc]

lemma beta_pos (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < α * (1 - α) :=
  mul_pos hα.1 (by linarith [hα.2])

lemma abs_phi (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℝ) (x : X) : |phi ε P Q α t x| ≤ cc ε α :=
  abs_Phi _ _ _ (cc_pos ε α hε hα).le (beta_pos α hα) _

lemma measurable_LL (P Q : Measure X) : Measurable (LL P Q) :=
  ((Measure.measurable_rnDeriv P (P + Q)).div (Measure.measurable_rnDeriv Q (P + Q))).ennreal_log

lemma measurable_phi (ε : ℝ) (P Q : Measure X) (α t : ℝ) : Measurable (phi ε P Q α t) := by
  unfold phi Phi
  refine Measurable.add (Measurable.const_mul ?_ _) measurable_const
  exact (measurable_const.min (measurable_const.max (measurable_LL P Q))).ereal_toReal

/-- continuity of `phi` along sequences -/
lemma tendsto_phi (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) (α t : ℕ → ℝ) (α₀ t₀ : ℝ)
    (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) (x : X) :
    Tendsto (fun n => phi ε P Q (α n) (t n) x) atTop (𝓝 (phi ε P Q α₀ t₀ x)) := by
  have hc : Tendsto (fun n => cc ε (α n)) atTop (𝓝 (cc ε α₀)) := by
    unfold cc alphaTilde
    exact ((h1.min (tendsto_const_nhds.sub h1)).mul_const ε).div_const 2
  have hβ : Tendsto (fun n => α n * (1 - α n)) atTop (𝓝 (α₀ * (1 - α₀))) :=
    h1.mul (tendsto_const_nhds.sub h1)
  unfold phi
  generalize LL P Q x = L
  induction L using EReal.rec with
  | bot =>
    rw [Phi_bot _ _ _ (cc_pos ε α₀ hε hα₀).le (beta_pos α₀ hα₀)]
    refine hc.neg.congr fun n => ?_
    rw [Phi_bot _ _ _ (cc_pos ε (α n) hε (hα n)).le (beta_pos (α n) (hα n))]
  | coe l =>
    rw [Phi_coe _ _ _ _ (beta_pos α₀ hα₀)]
    refine (hc.min (hc.neg.max (hβ.mul (tendsto_const_nhds.add h2)))).congr fun n => ?_
    rw [Phi_coe _ _ _ _ (beta_pos (α n) (hα n))]
  | top =>
    rw [Phi_top _ _ _ (beta_pos α₀ hα₀).ne']
    refine hc.congr fun n => ?_
    rw [Phi_top _ _ _ (beta_pos (α n) (hα n)).ne']

/-- uniform bound `cc/α ≤ ε/2` -/
lemma cc_div_le (ε α : ℝ) (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cc ε α / α ≤ ε / 2 ∧ cc ε α / (1 - α) ≤ ε / 2 := by
  have h1 : 0 < 1 - α := by linarith [hα.2]
  unfold cc alphaTilde
  constructor
  · rw [div_le_iff₀ hα.1]
    have := mul_le_mul_of_nonneg_right (min_le_left α (1 - α)) hε.le
    linarith
  · rw [div_le_iff₀ h1]
    have := mul_le_mul_of_nonneg_right (min_le_right α (1 - α)) hε.le
    linarith

/-- dominated convergence along `phi` -/
lemma tendsto_int (ε : ℝ) (hε : 0 < ε) (P Q μ : Measure X) [IsFiniteMeasure μ] (α t : ℕ → ℝ)
    (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀))
    (F : ℕ → X → ℝ) (F₀ : X → ℝ) (hF : ∀ n, Measurable (F n)) (C : ℝ) (hC : ∀ n x, |F n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => phi ε P Q (α n) (t n) x) atTop (𝓝 (phi ε P Q α₀ t₀ x)) →
      Tendsto (fun n => F n x) atTop (𝓝 (F₀ x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, F₀ x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hF n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC n x)
    (ae_of_all _ fun x => hlim x (tendsto_phi ε hε P Q α t α₀ t₀ hα hα₀ h1 h2 x))

noncomputable def At (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ := AA P α (phi ε P Q α t)
noncomputable def Bt (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ := BB Q α (phi ε P Q α t)

section sol
variable (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
include hε

lemma abs_expA (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    |-phi ε P Q α t x / α| ≤ ε / 2 :=
  (abs_neg_div α (cc ε α) hα.1 _ (abs_phi ε hε P Q α hα t) x).trans (cc_div_le ε α hε hα).1

lemma abs_expB (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    |phi ε P Q α t x / (1 - α)| ≤ ε / 2 :=
  (abs_pos_div (1 - α) (cc ε α) (by linarith [hα.2]) _ (abs_phi ε hε P Q α hα t) x).trans
    (cc_div_le ε α hε hα).2

omit [IsProbabilityMeasure Q] in
lemma abs_logA (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) [IsProbabilityMeasure Q] :
    |Real.log (At ε P Q α t)| ≤ ε / 2 := by
  have hi := integrable_exp_bdd P _ ((measurable_phi ε P Q α t).neg.div_const α) (ε / 2)
    (abs_expA ε hε P Q α t hα)
  have hlo : Real.exp (-(ε / 2)) ≤ At ε P Q α t := by
    have := integral_mono (integrable_const (Real.exp (-(ε / 2)))) hi
      (fun x => Real.exp_le_exp.2 (neg_le_of_abs_le (abs_expA ε hε P Q α t hα x)))
    simpa [At, AA] using this
  have hhi : At ε P Q α t ≤ Real.exp (ε / 2) := by
    have := integral_mono hi (integrable_const (Real.exp (ε / 2)))
      (fun x => Real.exp_le_exp.2 (le_of_abs_le (abs_expA ε hε P Q α t hα x)))
    simpa [At, AA] using this
  have hpos : 0 < At ε P Q α t := (Real.exp_pos _).trans_le hlo
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 hlo, (Real.log_le_iff_le_exp hpos).2 hhi⟩

omit [IsProbabilityMeasure P] in
lemma abs_logB (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) [IsProbabilityMeasure P] :
    |Real.log (Bt ε P Q α t)| ≤ ε / 2 := by
  have hi := integrable_exp_bdd Q _ ((measurable_phi ε P Q α t).div_const (1 - α)) (ε / 2)
    (abs_expB ε hε P Q α t hα)
  have hlo : Real.exp (-(ε / 2)) ≤ Bt ε P Q α t := by
    have := integral_mono (integrable_const (Real.exp (-(ε / 2)))) hi
      (fun x => Real.exp_le_exp.2 (neg_le_of_abs_le (abs_expB ε hε P Q α t hα x)))
    simpa [Bt, BB] using this
  have hhi : Bt ε P Q α t ≤ Real.exp (ε / 2) := by
    have := integral_mono hi (integrable_const (Real.exp (ε / 2)))
      (fun x => Real.exp_le_exp.2 (le_of_abs_le (abs_expB ε hε P Q α t hα x)))
    simpa [Bt, BB] using this
  have hpos : 0 < Bt ε P Q α t := (Real.exp_pos _).trans_le hlo
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 hlo, (Real.log_le_iff_le_exp hpos).2 hhi⟩

omit [IsProbabilityMeasure Q] in
lemma At_pos (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < At ε P Q α t :=
  AA_pos P α (cc ε α) hα _ (measurable_phi ε P Q α t) (abs_phi ε hε P Q α hα t)

omit [IsProbabilityMeasure P] in
lemma Bt_pos (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < Bt ε P Q α t :=
  BB_pos Q α (cc ε α) hα _ (measurable_phi ε P Q α t) (abs_phi ε hε P Q α hα t)

lemma tendsto_At (α t : ℕ → ℝ) (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => At ε P Q (α n) (t n)) atTop (𝓝 (At ε P Q α₀ t₀)) := by
  refine tendsto_int ε hε P Q P α t α₀ t₀ hα hα₀ h1 h2
    (fun n x => Real.exp (-phi ε P Q (α n) (t n) x / α n)) _
    (fun n => Real.measurable_exp.comp ((measurable_phi ε P Q _ _).neg.div_const _))
    (Real.exp (ε / 2)) (fun n x => ?_) (fun x hx => ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (abs_expA ε hε P Q _ _ (hα n) x))
  · exact (Real.continuous_exp.tendsto _).comp (hx.neg.div h1 hα₀.1.ne')

lemma tendsto_Bt (α t : ℕ → ℝ) (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => Bt ε P Q (α n) (t n)) atTop (𝓝 (Bt ε P Q α₀ t₀)) := by
  have h10 : 1 - α₀ ≠ 0 := by have := hα₀.2; intro h; linarith
  refine tendsto_int ε hε P Q Q α t α₀ t₀ hα hα₀ h1 h2
    (fun n x => Real.exp (phi ε P Q (α n) (t n) x / (1 - α n))) _
    (fun n => Real.measurable_exp.comp ((measurable_phi ε P Q _ _).div_const _))
    (Real.exp (ε / 2)) (fun n x => ?_) (fun x hx => ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (abs_expB ε hε P Q _ _ (hα n) x))
  · exact (Real.continuous_exp.tendsto _).comp (hx.div (tendsto_const_nhds.sub h1) h10)

/-- `t` solves the balancing equation -/
def IsSol (ε : ℝ) (P Q : Measure X) (α t : ℝ) : Prop :=
  t = Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t)

lemma exists_sol (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ∃ t, IsSol ε P Q α t := by
  set h : ℝ → ℝ := fun t => t - (Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t)) with hh
  have hcont : Continuous h := by
    refine continuous_iff_seqContinuous.2 fun u t₀ hu => ?_
    have hA := tendsto_At ε hε P Q (fun _ => α) u α t₀ (fun _ => hα) hα tendsto_const_nhds hu
    have hB := tendsto_Bt ε hε P Q (fun _ => α) u α t₀ (fun _ => hα) hα tendsto_const_nhds hu
    exact hu.sub ((hB.log (Bt_pos ε hε P Q α t₀ hα).ne').sub (hA.log (At_pos ε hε P Q α t₀ hα).ne'))
  have hlo : h (-ε - 1) ≤ 0 := by
    have h1 := abs_le.1 (abs_logA ε hε P Q α (-ε - 1) hα)
    have h2 := abs_le.1 (abs_logB ε hε P Q α (-ε - 1) hα)
    simp only [hh]; linarith [h1.2, h2.1]
  have hhi : 0 ≤ h (ε + 1) := by
    have h1 := abs_le.1 (abs_logA ε hε P Q α (ε + 1) hα)
    have h2 := abs_le.1 (abs_logB ε hε P Q α (ε + 1) hα)
    simp only [hh]; linarith [h1.1, h2.2]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -ε - 1 ≤ ε + 1) hcont.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨t, by unfold IsSol; simp only [hh] at ht; linarith⟩

end sol

/-! ### densities of the tilted measures and the first order condition -/

lemma dens_tilted (P ρ : Measure X) [SigmaFinite P] [SigmaFinite ρ] (g : X → ℝ)
    (hg : Measurable g) :
    ∀ᵐ x ∂ρ, dens (P.tilted g) ρ x = Real.exp (g x) / (∫ z, Real.exp (g z) ∂P) * dens P ρ x :=
  toReal_rnDeriv_tilted_left P hg.aemeasurable

section dens
variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma acP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
lemma acQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P

lemma ae_pq : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ≠ ⊤ ∧ Q.rnDeriv (P + Q) x ≠ ⊤ ∧
    dens P (P + Q) x + dens Q (P + Q) x = 1 := by
  filter_upwards [Measure.rnDeriv_lt_top P (P + Q), Measure.rnDeriv_lt_top Q (P + Q),
    Measure.rnDeriv_add P Q (P + Q), Measure.rnDeriv_self (P + Q)] with x h1 h2 h3 h4
  refine ⟨h1.ne, h2.ne, ?_⟩
  unfold dens
  rw [← ENNReal.toReal_add h1.ne h2.ne]
  rw [h4, Pi.add_apply] at h3
  rw [← h3]; simp

end dens

/-- pointwise first order condition -/
lemma foc_point (c β t : ℝ) (hc : 0 < c) (hβ : 0 < β) (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    (Phi c β t (ENNReal.log (p / q)) < c →
      p.toReal ≤ q.toReal * Real.exp (Phi c β t (ENNReal.log (p / q)) / β - t)) ∧
    (-c < Phi c β t (ENNReal.log (p / q)) →
      q.toReal * Real.exp (Phi c β t (ENNReal.log (p / q)) / β - t) ≤ p.toReal) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hp0 : p = 0
    · subst hp0; simp
    rw [ENNReal.div_zero hp0, ENNReal.log_top, Phi_top c β t hβ.ne']
    simp
  by_cases hp0 : p = 0
  · subst hp0
    rw [ENNReal.zero_div, ENNReal.log_zero, Phi_bot c β t hc.le hβ]
    exact ⟨fun _ => by rw [ENNReal.toReal_zero]; positivity,
      fun h => absurd h (lt_irrefl _)⟩
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hl : ENNReal.log (p / q) = ((Real.log (p.toReal / q.toReal) : ℝ) : EReal) := by
    have : p / q = ENNReal.ofReal (p.toReal / q.toReal) := by
      rw [ENNReal.ofReal_div_of_pos hq', ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hq]
    rw [this, ENNReal.log_ofReal_of_pos (div_pos hp' hq')]
  rw [hl, Phi_coe c β t _ hβ]
  set l := Real.log (p.toReal / q.toReal) with hldef
  have hpl : p.toReal = q.toReal * Real.exp l := by
    rw [hldef, Real.exp_log (div_pos hp' hq')]; field_simp
  set f := min c (max (-c) (β * (l + t))) with hf
  constructor
  · intro h
    have hm : max (-c) (β * (l + t)) < c := by
      by_contra hh
      rw [hf, min_eq_left (not_lt.1 hh)] at h
      exact lt_irrefl _ h
    have : β * (l + t) ≤ f := by
      rw [hf, min_eq_right hm.le]; exact le_max_right _ _
    rw [hpl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq'.le
    have : l + t ≤ f / β := by rw [le_div_iff₀ hβ]; linarith
    linarith
  · intro h
    have : f ≤ β * (l + t) := by
      rcases le_total (-c) (β * (l + t)) with h' | h'
      · rw [hf, max_eq_right h']; exact min_le_right _ _
      · rw [hf, max_eq_left h', min_eq_right (by linarith)] at h
        exact absurd h (lt_irrefl _)
    rw [hpl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq'.le
    have : f / β ≤ l + t := by rw [div_le_iff₀ hβ]; linarith
    linarith

/-- the comparison of `r = e^{-v/α} p / A` and `s = e^{v/(1-α)} q / B` -/
lemma rs_iff (α v A B p q : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 0 < B) :
    (p ≤ q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A)) ↔
      Real.exp (-v / α) / A * p ≤ Real.exp (v / (1 - α)) / B * q) ∧
    (q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A)) ≤ p ↔
      Real.exp (v / (1 - α)) / B * q ≤ Real.exp (-v / α) / A * p) := by
  have h1 : α ≠ 0 := hα.1.ne'
  have h2 : 1 - α ≠ 0 := by have := hα.2; intro h; linarith
  have e : Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A))
      = Real.exp (v / (1 - α)) / Real.exp (-v / α) * (A / B) := by
    have : v / (α * (1 - α)) = v / (1 - α) - -v / α := by field_simp; ring
    rw [this, Real.exp_sub, Real.exp_sub (Real.log B), Real.exp_log hA, Real.exp_log hB,
      Real.exp_sub]
    field_simp
  have key : Real.exp (v / (1 - α)) / B * q
      = Real.exp (-v / α) / A * (q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A))) := by
    rw [e]
    have := (Real.exp_pos (-v / α)).ne'
    have := hA.ne'
    have := hB.ne'
    field_simp
  have hk : 0 < Real.exp (-v / α) / A := div_pos (Real.exp_pos _) hA
  rw [key]
  exact ⟨(mul_le_mul_iff_right₀ hk).symm, (mul_le_mul_iff_right₀ hk).symm⟩

/-- the solution saturates the TV bound -/
lemma tv_saturate (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    2 * cc ε α * tvDist (Rm P α (phi ε P Q α t)) (Sm Q α (phi ε P Q α t))
      = (∫ x, phi ε P Q α t x ∂(Rm P α (phi ε P Q α t)))
        - ∫ x, phi ε P Q α t x ∂(Sm Q α (phi ε P Q α t)) := by
  set φ := phi ε P Q α t with hφ
  have hm : Measurable φ := measurable_phi ε P Q α t
  have hb : ∀ x, |φ x| ≤ cc ε α := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα φ hm hb
  have := Sm_prob Q α (cc ε α) hα φ hm hb
  have hR : Rm P α φ ≪ P + Q := (tilted_absolutelyContinuous P _).trans (acP P Q)
  have hS : Sm Q α φ ≪ P + Q := (tilted_absolutelyContinuous Q _).trans (acQ P Q)
  have hg := tv_gap (Rm P α φ) (Sm Q α φ) (P + Q) hR hS (cc ε α) φ hm hb
  rw [← sub_eq_zero, hg.2.2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [dens_tilted P (P + Q) (fun x => -φ x / α) (hm.neg.div_const _),
    dens_tilted Q (P + Q) (fun x => φ x / (1 - α)) (hm.div_const _), ae_pq P Q] with x h1 h2 h3
  have hr : dens (Rm P α φ) (P + Q) x
      = Real.exp (-φ x / α) / At ε P Q α t * dens P (P + Q) x := h1
  have hs : dens (Sm Q α φ) (P + Q) x
      = Real.exp (φ x / (1 - α)) / Bt ε P Q α t * dens Q (P + Q) x := h2
  have hfoc := foc_point (cc ε α) (α * (1 - α)) t (cc_pos ε α hε hα) (beta_pos α hα)
    _ _ h3.1 h3.2.1
  change (φ x < cc ε α → dens P (P + Q) x ≤ dens Q (P + Q) x * Real.exp (φ x / (α * (1 - α)) - t))
    ∧ (-(cc ε α) < φ x →
      dens Q (P + Q) x * Real.exp (φ x / (α * (1 - α)) - t) ≤ dens P (P + Q) x) at hfoc
  have hiff := rs_iff α (φ x) _ _ (dens P (P + Q) x) (dens Q (P + Q) x) hα
    (At_pos ε hε P Q α t hα) (Bt_pos ε hε P Q α t hα)
  have ht' : Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t) = t := ht.symm
  rw [ht', ← hr, ← hs] at hiff
  simp only [Pi.zero_apply]
  have hbx := abs_le.1 (hb x)
  rcases lt_trichotomy (dens (Rm P α φ) (P + Q) x) (dens (Sm Q α φ) (P + Q) x) with h | h | h
  · have hv : φ x = -(cc ε α) := by
      rcases hbx.1.eq_or_lt with h' | h'
      · exact h'.symm
      exact absurd (hiff.2.1 (hfoc.2 h')) (not_le.2 h)
    rw [hv, abs_of_neg (sub_neg.2 h)]; ring
  · rw [h]; simp
  · have hv : φ x = cc ε α := by
      rcases hbx.2.eq_or_lt with h' | h'
      · exact h'
      exact absurd (hiff.1.1 (hfoc.1 h')) (not_le.2 h)
    rw [hv, abs_of_pos (sub_pos.2 h)]; ring

/-- value of the primal at the solution -/
lemma primal_at_sol (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    klTvObj ε P Q α (Rm P α (phi ε P Q α t)) (Sm Q α (phi ε P Q α t))
      = ENNReal.ofReal (GG P Q α (phi ε P Q α t)) ∧
    0 ≤ GG P Q α (phi ε P Q α t) := by
  have hm : Measurable (phi ε P Q α t) := measurable_phi ε P Q α t
  have hb := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα _ hm hb
  have := Sm_prob Q α (cc ε α) hα _ hm hb
  have hR := Rm_kl_ne_top P α (cc ε α) hα _ hm hb
  have hS := Sm_kl_ne_top Q α (cc ε α) hα _ hm hb
  have hid := identity P Q α (cc ε α) hα _ hm hb _ _ hR hS
  rw [klDiv_self, klDiv_self, ← tv_saturate ε hε P Q α t hα ht] at hid
  simp only [ENNReal.toReal_zero, mul_zero, add_zero, sub_self] at hid
  rw [two_cc] at hid
  refine ⟨?_, ?_⟩
  · rw [klTvObj_eq ε hε.le P Q _ _ α (Set.Ioo_subset_Icc_self hα) hR hS, hid]
  · rw [← hid]
    have h1 : 0 ≤ 1 - α := by linarith [hα.2]
    exact add_nonneg (add_nonneg (mul_nonneg hα.1.le ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg))
      (mul_nonneg (mul_nonneg (alphaTilde_nonneg α (Set.Ioo_subset_Icc_self hα)) hε.le)
        (tv_nonneg _ _))

lemma inf_at_sol (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    klTvInf ε P Q α = ENNReal.ofReal (GG P Q α (phi ε P Q α t)) := by
  have hm : Measurable (phi ε P Q α t) := measurable_phi ε P Q α t
  have hb := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα _ hm hb
  have := Sm_prob Q α (cc ε α) hα _ hm hb
  refine le_antisymm ?_ (weak_inf ε hε P Q α hα _ hm hb)
  rw [← (primal_at_sol ε hε P Q α t hα ht).1]
  exact klTvInf_le ε P Q α _ _ inferInstance inferInstance

/-- complementary slackness: a dual maximizer against any primal minimizer -/
lemma slack (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) (hG0 : 0 ≤ GG P Q α φ)
    (hG : klTvInf ε P Q α = ENNReal.ofReal (GG P Q α φ))
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α R S = klTvInf ε P Q α) :
    R = Rm P α φ ∧ S = Sm Q α φ ∧
      2 * cc ε α * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S) = 0 := by
  have hne : klTvObj ε P Q α R S ≠ ⊤ := by rw [hmin, hG]; exact ENNReal.ofReal_ne_top
  obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q R S α hα hne
  have hval : α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + 2 * cc ε α * tvDist R S = GG P Q α φ := by
    have := klTvObj_toReal ε hε.le P Q R S α (Set.Ioo_subset_Icc_self hα) hR hS
    rw [hmin, hG, ENNReal.toReal_ofReal hG0] at this
    rw [two_cc]; exact this.symm
  have hid := identity P Q α (cc ε α) hα φ hφ hb R S hR hS
  have hg := tv_gap R S (R + S) (Measure.AbsolutelyContinuous.rfl.add_right S)
    (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right R) (cc ε α) φ hφ hb
  have hg0 := integral_nonneg_of_ae (μ := R + S) (ae_of_all _ hg.2.1)
  rw [← hg.2.2] at hg0
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h1 : 0 ≤ α * (klDiv R (Rm P α φ)).toReal := mul_nonneg hα.1.le ENNReal.toReal_nonneg
  have h2 : 0 ≤ (1 - α) * (klDiv S (Sm Q α φ)).toReal := mul_nonneg h1α.le ENNReal.toReal_nonneg
  have z1 : α * (klDiv R (Rm P α φ)).toReal = 0 := by linarith
  have z2 : (1 - α) * (klDiv S (Sm Q α φ)).toReal = 0 := by linarith
  have z3 : 2 * cc ε α * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S) = 0 := by linarith
  have := Rm_prob P α (cc ε α) hα _ hφ hb
  have := Sm_prob Q α (cc ε α) hα _ hφ hb
  have t1 := (gibbs R P _ (hφ.neg.div_const α) (cc ε α / α)
    (abs_neg_div α _ hα.1 φ hb) hR).1
  have t2 := (gibbs S Q _ (hφ.div_const (1 - α)) (cc ε α / (1 - α))
    (abs_pos_div (1 - α) _ h1α φ hb) hS).1
  have k1 : klDiv R (Rm P α φ) = 0 := by
    have := (mul_eq_zero.1 z1).resolve_left hα.1.ne'
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right t1
  have k2 : klDiv S (Sm Q α φ) = 0 := by
    have := (mul_eq_zero.1 z2).resolve_left h1α.ne'
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right t2
  exact ⟨klDiv_eq_zero_iff.1 k1, klDiv_eq_zero_iff.1 k2, z3⟩

/-! ### one-sided balancing at a maximizer -/

end PrivBayesTest.Dev.Dual
end

section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace PrivBayesTest.Dev.Dual25

open PrivBayesTest.Dev.Dual

variable {X : Type*} [MeasurableSpace X]

lemma lint_pos (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f) :
    0 < ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂P := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (f x))) :=
    (Real.measurable_exp.comp hf).ennreal_ofReal
  refine (lintegral_pos_iff_support hm).2 ?_
  have : (Function.support fun x => ENNReal.ofReal (Real.exp (f x))) = Set.univ := by
    ext x; simp [Real.exp_pos]
  rw [this]; simp

lemma holder (P : Measure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((1 - t) * f x + t * g x)) ∂P ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂P) ^ (1 - t)
        * (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P) ^ t := by
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
    (ENNReal.lintegral_mul_norm_pow_le (Real.measurable_exp.comp hf).ennreal_ofReal.aemeasurable
      (Real.measurable_exp.comp hg).ennreal_ofReal.aemeasurable (by linarith) ht0 (by ring))
  simp only [Function.comp]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add]
  congr 2; ring

lemma dualObj_bot (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ) (hφ : Measurable φ)
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x / α)) ∂P) = ⊤ ∨
      (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (1 - α))) ∂Q) = ⊤) :
    dualObj P Q α φ = ⊥ := by
  have h1 : (0 : EReal) < (α : EReal) := by exact_mod_cast hα.1
  have h2 : (0 : EReal) < ((1 - α : ℝ) : EReal) := by
    exact_mod_cast (by linarith [hα.2] : (0 : ℝ) < 1 - α)
  unfold dualObj
  rcases h with h | h
  · rw [h, ENNReal.log_top, EReal.neg_mul, EReal.mul_top_of_pos h1, EReal.neg_top,
      EReal.bot_sub]
  · rw [h, ENNReal.log_top, EReal.mul_top_of_pos h2, EReal.sub_top]

lemma dualObj_fin (P Q : Measure X) (α : ℝ) (φ : X → ℝ) (a b : ℝ)
    (ha : ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x / α)) ∂P) = (a : EReal))
    (hb : ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (1 - α))) ∂Q) = (b : EReal)) :
    dualObj P Q α φ = ((-α * a - (1 - α) * b : ℝ) : EReal) := by
  unfold dualObj
  rw [ha, hb]
  norm_cast

lemma log_fin (I : ℝ≥0∞) (h0 : 0 < I) (h1 : I ≠ ⊤) :
    ENNReal.log I = ((Real.log I.toReal : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal h1]
  rw [ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h0.ne' h1)]

lemma log_le_comb (I J K : ℝ≥0∞) (hI : 0 < I) (hI' : I ≠ ⊤) (hJ : 0 < J) (hJ' : J ≠ ⊤)
    (hK : 0 < K) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : K ≤ I ^ (1 - t) * J ^ t) :
    K ≠ ⊤ ∧ Real.log K.toReal ≤ (1 - t) * Real.log I.toReal + t * Real.log J.toReal := by
  have h1 : I ^ (1 - t) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hI'
  have h2 : J ^ t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ht0 hJ'
  have h3 := ENNReal.mul_ne_top h1 h2
  have hK' : K ≠ ⊤ := ne_top_of_le_ne_top h3 h
  refine ⟨hK', ?_⟩
  have hIr := ENNReal.toReal_pos hI.ne' hI'
  have hJr := ENNReal.toReal_pos hJ.ne' hJ'
  have := ENNReal.toReal_mono h3 h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at this
  have := Real.log_le_log (ENNReal.toReal_pos hK.ne' hK') this
  rwa [Real.log_mul (Real.rpow_pos_of_pos hIr _).ne' (Real.rpow_pos_of_pos hJr _).ne',
    Real.log_rpow hIr, Real.log_rpow hJr] at this

lemma concave (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ ψ : X → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : EReal) * dualObj P Q α φ + ((t : ℝ) : EReal) * dualObj P Q α ψ ≤
      dualObj P Q α (fun x => (1 - t) * φ x + t * ψ x) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simp
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    simp
  have ht' : (0 : EReal) < ((t : ℝ) : EReal) := by exact_mod_cast h0
  have ht'' : (0 : EReal) < ((1 - t : ℝ) : EReal) := by
    exact_mod_cast (by linarith : (0 : ℝ) < 1 - t)
  have hmA : ∀ f : X → ℝ, Measurable f → Measurable (fun x => -f x / α) :=
    fun f hf => hf.neg.div_const _
  have hmB : ∀ f : X → ℝ, Measurable f → Measurable (fun x => f x / (1 - α)) :=
    fun f hf => hf.div_const _
  by_cases hbad : ((∫⁻ x, ENNReal.ofReal (Real.exp (-φ x / α)) ∂P) = ⊤ ∨
      (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (1 - α))) ∂Q) = ⊤)
  · rw [dualObj_bot P Q α hα φ hφ hbad, EReal.mul_bot_of_pos ht'', EReal.bot_add]
    exact bot_le
  by_cases hbad' : ((∫⁻ x, ENNReal.ofReal (Real.exp (-ψ x / α)) ∂P) = ⊤ ∨
      (∫⁻ x, ENNReal.ofReal (Real.exp (ψ x / (1 - α))) ∂Q) = ⊤)
  · rw [dualObj_bot P Q α hα ψ hψ hbad', EReal.mul_bot_of_pos ht', EReal.add_bot]
    exact bot_le
  rw [not_or] at hbad hbad'
  have hm : Measurable (fun x => (1 - t) * φ x + t * ψ x) :=
    (hφ.const_mul _).add (hψ.const_mul _)
  have hA : (∫⁻ x, ENNReal.ofReal (Real.exp (-((1 - t) * φ x + t * ψ x) / α)) ∂P) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x / α)) ∂P) ^ (1 - t)
        * (∫⁻ x, ENNReal.ofReal (Real.exp (-ψ x / α)) ∂P) ^ t := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (holder P _ _ (hmA φ hφ) (hmA ψ hψ) t h0.le h1.le)
    congr 2; ring
  have hB : (∫⁻ x, ENNReal.ofReal (Real.exp (((1 - t) * φ x + t * ψ x) / (1 - α))) ∂Q) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (1 - α))) ∂Q) ^ (1 - t)
        * (∫⁻ x, ENNReal.ofReal (Real.exp (ψ x / (1 - α))) ∂Q) ^ t := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (holder Q _ _ (hmB φ hφ) (hmB ψ hψ) t h0.le h1.le)
    congr 2; ring
  have pA := lint_pos P _ (hmA φ hφ)
  have pA' := lint_pos P _ (hmA ψ hψ)
  have pAm := lint_pos P _ (hmA _ hm)
  have pB := lint_pos Q _ (hmB φ hφ)
  have pB' := lint_pos Q _ (hmB ψ hψ)
  have pBm := lint_pos Q _ (hmB _ hm)
  obtain ⟨fA, lA⟩ := log_le_comb _ _ _ pA hbad.1 pA' hbad'.1 pAm t h0.le h1.le hA
  obtain ⟨fB, lB⟩ := log_le_comb _ _ _ pB hbad.2 pB' hbad'.2 pBm t h0.le h1.le hB
  rw [dualObj_fin P Q α φ _ _ (log_fin _ pA hbad.1) (log_fin _ pB hbad.2),
    dualObj_fin P Q α ψ _ _ (log_fin _ pA' hbad'.1) (log_fin _ pB' hbad'.2),
    dualObj_fin P Q α _ _ _ (log_fin _ pAm fA) (log_fin _ pBm fB),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have e1 := mul_le_mul_of_nonneg_left lA hα.1.le
  have e2 := mul_le_mul_of_nonneg_left lB (by linarith [hα.2] : (0 : ℝ) ≤ 1 - α)
  linarith

lemma neg_log_int (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → ℝ) (k M : ℝ)
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) (h : ∀ᵐ x ∂μ, f x = g x + k) :
    -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)
      = ((-(Real.log (∫ x, Real.exp (g x) ∂μ) + k) : ℝ) : EReal) := by
  have hi := integrable_exp_bdd μ g hg M hM
  have e : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)
      = ENNReal.ofReal ((∫ x, Real.exp (g x) ∂μ) * Real.exp k) := by
    rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (hi.mul_const _)
      (ae_of_all _ fun _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, Real.exp_add]
  rw [e, ENNReal.log_ofReal_of_pos (mul_pos (integral_exp_pos hi) (Real.exp_pos _)),
    Real.log_mul (integral_exp_pos hi).ne' (Real.exp_pos _).ne', Real.log_exp]
  norm_cast

end PrivBayesTest.Dev.Dual25

namespace PrivBayesTest

theorem chk_proposition_2_5 {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ φ ψ : X → ℝ, Measurable φ → Measurable ψ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : EReal) * dualObj P Q α φ + ((t : ℝ) : EReal) * dualObj P Q α ψ ≤
          dualObj P Q α (fun x => (1 - t) * φ x + t * ψ x)) ∧
      ∀ ε : ℝ, 0 < ε →
        (∃ φ : X → ℝ, Measurable φ ∧ (∀ x, |φ x| ≤ alphaTilde α * ε / 2) ∧
          ∀ ψ : X → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ alphaTilde α * ε / 2) →
            dualObj P Q α ψ ≤ dualObj P Q α φ) ∧
        ∀ φ : X → ℝ, Measurable φ → (∀ x, |φ x| ≤ alphaTilde α * ε / 2) →
          (∀ ψ : X → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ alphaTilde α * ε / 2) →
            dualObj P Q α ψ ≤ dualObj P Q α φ) →
          ∃ t : ℝ,
            (∀ᵐ x ∂(P + Q), φ x = α * (1 - α) * (clipLLR P Q
                (-(alphaTilde α * ε / 2) / (α * (1 - α)) - t)
                (alphaTilde α * ε / 2 / (α * (1 - α)) - t) x + t)) ∧
            ((klTvInf ε P Q α : ENNReal) : EReal) =
              -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * clipLLR P Q
                (-(alphaTilde α * ε / 2) / (α * (1 - α)) - t)
                (alphaTilde α * ε / 2 / (α * (1 - α)) - t) x)) ∂P) ∧
            ((klTvInf ε P Q α : ENNReal) : EReal) =
              -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (α * clipLLR P Q
                (-(alphaTilde α * ε / 2) / (α * (1 - α)) - t)
                (alphaTilde α * ε / 2 / (α * (1 - α)) - t) x)) ∂Q) := by
  refine ⟨fun φ ψ hφ hψ t ht => Dev.Dual25.concave P Q α hα φ ψ hφ hψ t ht, fun ε hε => ?_⟩
  obtain ⟨t₀, ht₀⟩ := Dev.Dual.exists_sol ε hε P Q α hα
  have hm₀ : Measurable (Dev.Dual.phi ε P Q α t₀) := Dev.Dual.measurable_phi ε P Q α t₀
  have hb₀ := Dev.Dual.abs_phi ε hε P Q α hα t₀
  have hG₀ := (Dev.Dual.primal_at_sol ε hε P Q α t₀ hα ht₀).2
  have hI₀ := Dev.Dual.inf_at_sol ε hε P Q α t₀ hα ht₀
  have hmax₀ : ∀ ψ : X → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ alphaTilde α * ε / 2) →
      dualObj P Q α ψ ≤ dualObj P Q α (Dev.Dual.phi ε P Q α t₀) := by
    intro ψ hψ hbψ
    rw [Dev.Dual.dualObj_eq P Q α _ hα ψ hψ hbψ, Dev.Dual.dualObj_eq P Q α _ hα _ hm₀ hb₀,
      EReal.coe_le_coe_iff]
    have := Dev.Dual.weak_inf ε hε P Q α hα ψ hψ hbψ
    rw [hI₀] at this
    exact (ENNReal.ofReal_le_ofReal_iff hG₀).1 this
  refine ⟨⟨_, hm₀, hb₀, hmax₀⟩, fun φ hφ hb hmax => ?_⟩
  have hb' : ∀ x, |φ x| ≤ Dev.Dual.cc ε α := hb
  -- `φ` has the same value as the solution
  have hGeq : Dev.Dual.GG P Q α φ = Dev.Dual.GG P Q α (Dev.Dual.phi ε P Q α t₀) := by
    have h1 := hmax _ hm₀ hb₀
    have h2 := hmax₀ φ hφ hb
    have := le_antisymm h2 h1
    rw [Dev.Dual.dualObj_eq P Q α _ hα φ hφ hb,
      Dev.Dual.dualObj_eq P Q α _ hα _ hm₀ hb₀] at this
    exact_mod_cast this
  have := Dev.Dual.Rm_prob P α _ hα _ hm₀ hb₀
  have := Dev.Dual.Sm_prob Q α _ hα _ hm₀ hb₀
  have hmin : klTvObj ε P Q α (Dev.Dual.Rm P α (Dev.Dual.phi ε P Q α t₀))
      (Dev.Dual.Sm Q α (Dev.Dual.phi ε P Q α t₀)) = klTvInf ε P Q α := by
    rw [hI₀]; exact (Dev.Dual.primal_at_sol ε hε P Q α t₀ hα ht₀).1
  obtain ⟨hR, hS, hgap⟩ := Dev.Dual.slack ε hε P Q α hα φ hφ hb' (hGeq ▸ hG₀)
    (by rw [hGeq]; exact hI₀) _ _ hmin
  rw [hR, hS] at hgap
  have := Dev.Dual.Rm_prob P α _ hα φ hφ hb'
  have := Dev.Dual.Sm_prob Q α _ hα φ hφ hb'
  have hRac : Dev.Dual.Rm P α φ ≪ P + Q :=
    (tilted_absolutelyContinuous P _).trans (Dev.Dual.acP P Q)
  have hSac : Dev.Dual.Sm Q α φ ≪ P + Q :=
    (tilted_absolutelyContinuous Q _).trans (Dev.Dual.acQ P Q)
  have hg := Dev.Dual.tv_gap _ _ (P + Q) hRac hSac (Dev.Dual.cc ε α) φ hφ hb'
  rw [hg.2.2] at hgap
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg.2.1) hg.1).1 hgap
  set A := Dev.Dual.AA P α φ with hA
  set B := Dev.Dual.BB Q α φ with hB
  have hApos : 0 < A := Dev.Dual.AA_pos P α _ hα φ hφ hb'
  have hBpos : 0 < B := Dev.Dual.BB_pos Q α _ hα φ hφ hb'
  set t := Real.log B - Real.log A with ht
  have hc := Dev.Dual.cc_pos ε α hε hα
  have hβ := Dev.Dual.beta_pos α hα
  have hphi : ∀ᵐ x ∂(P + Q), φ x = Dev.Dual.phi ε P Q α t x := by
    filter_upwards [hae,
      Dev.Dual.dens_tilted P (P + Q) (fun x => -φ x / α) (hφ.neg.div_const _),
      Dev.Dual.dens_tilted Q (P + Q) (fun x => φ x / (1 - α)) (hφ.div_const _),
      Dev.Dual.ae_pq P Q] with x h0 h1 h2 h3
    have hr : Dev.Dual.dens (Dev.Dual.Rm P α φ) (P + Q) x
        = Real.exp (-φ x / α) / A * Dev.Dual.dens P (P + Q) x := h1
    have hs : Dev.Dual.dens (Dev.Dual.Sm Q α φ) (P + Q) x
        = Real.exp (φ x / (1 - α)) / B * Dev.Dual.dens Q (P + Q) x := h2
    have hiff := Dev.Dual.rs_iff α (φ x) A B (Dev.Dual.dens P (P + Q) x)
      (Dev.Dual.dens Q (P + Q) x) hα hApos hBpos
    rw [← ht, ← hr, ← hs] at hiff
    simp only [Pi.zero_apply] at h0
    set r := Dev.Dual.dens (Dev.Dual.Rm P α φ) (P + Q) x
    set s := Dev.Dual.dens (Dev.Dual.Sm Q α φ) (P + Q) x
    have hbx := abs_le.1 (hb' x)
    have f1 : φ x < Dev.Dual.cc ε α → Dev.Dual.dens P (P + Q) x
        ≤ Dev.Dual.dens Q (P + Q) x * Real.exp (φ x / (α * (1 - α)) - t) := by
      intro h
      apply hiff.1.2
      by_contra hh
      rw [not_le] at hh
      rw [abs_of_pos (sub_pos.2 hh), ← sub_mul] at h0
      exact (mul_pos (sub_pos.2 h) (sub_pos.2 hh)).ne' h0
    have f2 : -Dev.Dual.cc ε α < φ x → Dev.Dual.dens Q (P + Q) x
        * Real.exp (φ x / (α * (1 - α)) - t) ≤ Dev.Dual.dens P (P + Q) x := by
      intro h
      apply hiff.2.2
      by_contra hh
      rw [not_le] at hh
      rw [abs_of_neg (sub_neg.2 hh)] at h0
      have : 0 < (Dev.Dual.cc ε α + φ x) * (s - r) := mul_pos (by linarith) (sub_pos.2 hh)
      exact this.ne' (by rw [← h0]; ring)
    have hp0 : 0 ≤ Dev.Dual.dens P (P + Q) x := Dev.Dual.dens_nonneg _ _ _
    have hq0 : 0 ≤ Dev.Dual.dens Q (P + Q) x := Dev.Dual.dens_nonneg _ _ _
    unfold Dev.Dual.phi Dev.Dual.LL
    rcases hq0.eq_or_lt with hq | hq
    · have hq' : Q.rnDeriv (P + Q) x = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hq.symm).resolve_right h3.2.1
      have hp : 0 < Dev.Dual.dens P (P + Q) x := by linarith [h3.2.2]
      have hp' : P.rnDeriv (P + Q) x ≠ 0 := by
        intro h; unfold Dev.Dual.dens at hp; rw [h] at hp; simp at hp
      rw [hq', ENNReal.div_zero hp', ENNReal.log_top, Dev.Dual.Phi_top _ _ _ hβ.ne']
      by_contra hh
      have := f1 (lt_of_le_of_ne hbx.2 hh)
      rw [← hq, zero_mul] at this
      linarith
    have hq' : Q.rnDeriv (P + Q) x ≠ 0 := by
      intro h; unfold Dev.Dual.dens at hq; rw [h] at hq; simp at hq
    rcases hp0.eq_or_lt with hp | hp
    · have hp' : P.rnDeriv (P + Q) x = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hp.symm).resolve_right h3.1
      rw [hp', ENNReal.zero_div, ENNReal.log_zero, Dev.Dual.Phi_bot _ _ _ hc.le hβ]
      by_contra hh
      have := f2 (lt_of_le_of_ne hbx.1 (Ne.symm hh))
      rw [← hp] at this
      exact absurd this (not_le.2 (mul_pos hq (Real.exp_pos _)))
    have hp' : P.rnDeriv (P + Q) x ≠ 0 := by
      intro h; unfold Dev.Dual.dens at hp; rw [h] at hp; simp at hp
    have hl : ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)
        = ((Real.log (Dev.Dual.dens P (P + Q) x / Dev.Dual.dens Q (P + Q) x) : ℝ) : EReal) := by
      have : P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x
          = ENNReal.ofReal (Dev.Dual.dens P (P + Q) x / Dev.Dual.dens Q (P + Q) x) := by
        rw [ENNReal.ofReal_div_of_pos hq]
        unfold Dev.Dual.dens
        rw [ENNReal.ofReal_toReal h3.1, ENNReal.ofReal_toReal h3.2.1]
      rw [this, ENNReal.log_ofReal_of_pos (div_pos hp hq)]
    rw [hl, Dev.Dual.Phi_coe _ _ _ _ hβ]
    set l := Real.log (Dev.Dual.dens P (P + Q) x / Dev.Dual.dens Q (P + Q) x) with hldef
    have hpl : Dev.Dual.dens P (P + Q) x = Dev.Dual.dens Q (P + Q) x * Real.exp l := by
      rw [hldef, Real.exp_log (div_pos hp hq)]; field_simp
    have g1 : φ x < Dev.Dual.cc ε α → α * (1 - α) * (l + t) ≤ φ x := by
      intro h
      have := f1 h
      rw [hpl] at this
      have := Real.exp_le_exp.1 (le_of_mul_le_mul_left this hq)
      have : l + t ≤ φ x / (α * (1 - α)) := by linarith
      rw [le_div_iff₀ hβ] at this
      linarith
    have g2 : -Dev.Dual.cc ε α < φ x → φ x ≤ α * (1 - α) * (l + t) := by
      intro h
      have := f2 h
      rw [hpl] at this
      have := Real.exp_le_exp.1 (le_of_mul_le_mul_left this hq)
      have : φ x / (α * (1 - α)) ≤ l + t := by linarith
      rw [div_le_iff₀ hβ] at this
      linarith
    rcases hbx.2.eq_or_lt with h | h
    · have := g2 (by rw [h]; linarith)
      rw [h] at this ⊢
      rw [max_eq_right (by linarith), min_eq_left this]
    rcases hbx.1.eq_or_lt with h' | h'
    · have := g1 h
      rw [← h'] at this ⊢
      rw [max_eq_left this, min_eq_right (by linarith)]
    have e : φ x = α * (1 - α) * (l + t) := le_antisymm (g2 h') (g1 h)
    rw [← e, max_eq_right hbx.1, min_eq_right hbx.2]
  have hval : ((klTvInf ε P Q α : ENNReal) : EReal) = ((Dev.Dual.GG P Q α φ : ℝ) : EReal) := by
    rw [hI₀, ← hGeq, EReal.coe_ennreal_ofReal, max_eq_left (hGeq ▸ hG₀)]
  have h1α : (1 - α) ≠ 0 := by have := hα.2; intro h; linarith
  have h0α : α ≠ 0 := hα.1.ne'
  set ℓ : X → ℝ := fun x => clipLLR P Q (-(alphaTilde α * ε / 2) / (α * (1 - α)) - t)
    (alphaTilde α * ε / 2 / (α * (1 - α)) - t) x with hℓ
  have hclip : ∀ x, Dev.Dual.phi ε P Q α t x = α * (1 - α) * (ℓ x + t) :=
    fun x => Dev.Dual.phi_eq_clip ε P Q α t x
  have hℓae : ∀ᵐ x ∂(P + Q), ℓ x = φ x / (α * (1 - α)) - t := by
    filter_upwards [hphi] with x hx
    rw [hx, hclip x]
    field_simp
    ring
  refine ⟨t, ?_, ?_, ?_⟩
  · filter_upwards [hphi] with x hx
    exact hx.trans (hclip x)
  · have hP : ∀ᵐ x ∂P, (α - 1) * ℓ x = -φ x / α + (1 - α) * t := by
      filter_upwards [(Dev.Dual.acP P Q).ae_le hℓae] with x hx
      rw [hx]; field_simp; ring
    change _ = -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * ℓ x)) ∂P)
    rw [Dev.Dual25.neg_log_int P _ _ _ _ (hφ.neg.div_const _)
      (Dev.Dual.abs_neg_div α _ hα.1 φ hb') hP, hval]
    congr 1
    change _ = -(Real.log A + (1 - α) * t)
    unfold Dev.Dual.GG
    rw [← hA, ← hB, ht]
    ring
  · have hQ : ∀ᵐ x ∂Q, α * ℓ x = φ x / (1 - α) + (-(α * t)) := by
      filter_upwards [(Dev.Dual.acQ P Q).ae_le hℓae] with x hx
      rw [hx]; field_simp; ring
    change _ = -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (α * ℓ x)) ∂Q)
    rw [Dev.Dual25.neg_log_int Q _ _ _ _ (hφ.div_const _)
      (Dev.Dual.abs_pos_div (1 - α) _ (by linarith [hα.2]) φ hb') hQ, hval]
    congr 1
    change _ = -(Real.log B + -(α * t))
    unfold Dev.Dual.GG
    rw [← hA, ← hB, ht]
    ring

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_proposition_2_5 := @PrivBayesTest.chk_proposition_2_5
