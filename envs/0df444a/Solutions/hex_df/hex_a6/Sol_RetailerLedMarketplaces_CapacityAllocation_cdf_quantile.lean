-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.cdf_quantile
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:11:53.770167+00:00
-- url     : https://prove2.me/submissions/4d8e2738-23b3-4a66-ba30-67c6932a2251

import Definitions.hex_29.hex_13.Def_RetailerLedMarketplaces_CapacityAllocation_Allocation

open MeasureTheory Set RetailerMarketplace.Entry Filter Topology
noncomputable section

namespace RLMQuantileAux
open RetailerLedMarketplaces.CapacityAllocation

lemma cdf_eq (c : ℝ) (d : ProductLaw c) :
    cdf d = ⇑(ProbabilityTheory.cdf d.measure) := by
  haveI := d.probability
  funext x
  rw [ProbabilityTheory.cdf_eq_real]
  rfl

lemma singleton_zero (c : ℝ) (d : ProductLaw c) (x : ℝ) : d.measure {x} = 0 := by
  rw [d.has_density]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

lemma cdf_continuous (c : ℝ) (d : ProductLaw c) : Continuous (cdf d) := by
  haveI := d.probability
  rw [cdf_eq]
  have hmono : Monotone ⇑(ProbabilityTheory.cdf d.measure) :=
    (ProbabilityTheory.cdf d.measure).mono
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  have hr : Function.rightLim (⇑(ProbabilityTheory.cdf d.measure)) x =
      ProbabilityTheory.cdf d.measure x :=
    ((ProbabilityTheory.cdf d.measure).right_continuous x).rightLim_eq
  have hl : Function.leftLim (⇑(ProbabilityTheory.cdf d.measure)) x =
      ProbabilityTheory.cdf d.measure x := by
    have h1 := (ProbabilityTheory.cdf d.measure).measure_singleton x
    rw [ProbabilityTheory.measure_cdf, singleton_zero c d x] at h1
    have h2 : ProbabilityTheory.cdf d.measure x -
        Function.leftLim (⇑(ProbabilityTheory.cdf d.measure)) x ≤ 0 :=
      ENNReal.ofReal_eq_zero.1 h1.symm
    have h3 : Function.leftLim (⇑(ProbabilityTheory.cdf d.measure)) x ≤
        ProbabilityTheory.cdf d.measure x := hmono.leftLim_le le_rfl
    linarith
  rw [hl, hr]

lemma noAtoms (c : ℝ) (d : ProductLaw c) : NullSingletonClass d.measure := ⟨singleton_zero c d⟩

lemma measure_Ici_eq (c : ℝ) (d : ProductLaw c) (x : ℝ) :
    d.measure (Ici x) = ENNReal.ofReal (1 - cdf d x) := by
  haveI := d.probability
  haveI := noAtoms c d
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := d.measure)), cdf_eq,
    ← ProbabilityTheory.measure_cdf d.measure]
  rw [StieltjesFunction.measure_Ioi _ (ProbabilityTheory.tendsto_cdf_atTop _)]
  rw [ProbabilityTheory.measure_cdf]

lemma measure_Ico_eq (c : ℝ) (d : ProductLaw c) (x y : ℝ) :
    d.measure (Ico x y) = ENNReal.ofReal (cdf d y - cdf d x) := by
  haveI := d.probability
  haveI := noAtoms c d
  rw [measure_congr (Ico_ae_eq_Ioc (μ := d.measure)), cdf_eq,
    ← ProbabilityTheory.measure_cdf d.measure, StieltjesFunction.measure_Ioc]
  rw [ProbabilityTheory.measure_cdf]

lemma cdf_mono (c : ℝ) (d : ProductLaw c) : Monotone (cdf d) := by
  rw [cdf_eq]; exact (ProbabilityTheory.cdf d.measure).mono

lemma cdf_bounds (c : ℝ) (d : ProductLaw c) (x : ℝ) : 0 ≤ cdf d x ∧ cdf d x ≤ 1 := by
  rw [cdf_eq]
  exact ⟨ProbabilityTheory.cdf_nonneg _ x, ProbabilityTheory.cdf_le_one _ x⟩

lemma cdf_below (c : ℝ) (d : ProductLaw c) (x : ℝ) (hx : x ≤ c) : cdf d x = 0 := by
  unfold cdf G
  have : d.measure (Iic x) = 0 := measure_mono_null (Iic_subset_Iic.2 hx) d.below_cost
  rw [this]; rfl

lemma cdf_tendsto (c : ℝ) (d : ProductLaw c) : Tendsto (cdf d) atTop (𝓝 1) := by
  haveI := d.probability
  rw [cdf_eq]; exact ProbabilityTheory.tendsto_cdf_atTop _

end RLMQuantileAux

open RLMQuantileAux RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (d : ProductLaw p.c) :
    (∀ x : ℝ, d.measure {x} = 0) ∧
    Continuous (cdf d) ∧ Monotone (cdf d) ∧
    (∀ x : ℝ, 0 ≤ cdf d x ∧ cdf d x ≤ 1) ∧
    (∀ x : ℝ, x ≤ p.c → cdf d x = 0) ∧
    (∀ x : ℝ, d.measure (Ici x) = ENNReal.ofReal (1 - cdf d x)) ∧
    (∀ x y : ℝ, x ≤ y → d.measure (Ico x y) = ENNReal.ofReal (cdf d y - cdf d x)) ∧
    ∀ k ∈ Icc (0 : ℝ) 1,
      d.measure (upperTail p (capacityQuantile p d k)) = ENNReal.ofReal k ∧
      (k = 0 → capacityQuantile p d k = ⊤ ∧ upperTail p (capacityQuantile p d k) = ∅) ∧
      (k = 1 → capacityQuantile p d k = (p.c : EReal)) ∧
      (0 < k → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧ p.c ≤ q ∧ cdf d q = 1 - k ∧
        upperTail p (q : EReal) = Ici q) ∧
      (k < 1 → ∀ v : ℝ, p.c ≤ v → cdf d v ≤ 1 - k →
        (v : EReal) ≤ capacityQuantile p d k) := by
  have hcont := cdf_continuous p.c d
  have hIci := measure_Ici_eq p.c d
  refine ⟨singleton_zero p.c d, hcont, cdf_mono p.c d, cdf_bounds p.c d, cdf_below p.c d,
    hIci, fun x y _ => measure_Ico_eq p.c d x y, ?_⟩
  intro k hk
  have hupper : ∀ q : ℝ, p.c ≤ q → upperTail p (q : EReal) = Ici q := by
    intro q hq
    ext v
    simp only [upperTail, mem_setOf_eq, mem_Ici, EReal.coe_le_coe_iff]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨le_trans hq h, h⟩
  have htop : upperTail p (⊤ : EReal) = ∅ := by
    ext v
    simp [upperTail]
  -- the interior case 0 < k < 1
  have hint : 0 < k → k < 1 → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧ p.c ≤ q ∧
      cdf d q = 1 - k := by
    intro hk0 hk1
    set R : Set ℝ := {v | p.c ≤ v ∧ cdf d v ≤ 1 - k} with hR
    have hcR : p.c ∈ R := ⟨le_refl _, by rw [cdf_below p.c d p.c le_rfl]; linarith⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, 1 - k < cdf d B := by
      have := (cdf_tendsto p.c d).eventually (lt_mem_nhds (show 1 - k < 1 by linarith))
      exact this.exists
    have hbdd : BddAbove R := by
      refine ⟨B, fun v hv => ?_⟩
      by_contra h
      push Not at h
      have := cdf_mono p.c d h.le
      linarith [hv.2]
    have hclosed : IsClosed R :=
      isClosed_le continuous_const continuous_id |>.inter
        (isClosed_le hcont continuous_const)
    have hqR : sSup R ∈ R := hclosed.csSup_mem ⟨_, hcR⟩ hbdd
    set q := sSup R with hq
    have hgreat : IsGreatest {x : EReal | ∃ v : ℝ, p.c ≤ v ∧ cdf d v ≤ 1 - k ∧ x = (v : EReal)}
        (q : EReal) := by
      refine ⟨⟨q, hqR.1, hqR.2, rfl⟩, ?_⟩
      rintro x ⟨v, hv1, hv2, rfl⟩
      exact EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨hv1, hv2⟩)
    have hQ : capacityQuantile p d k = (q : EReal) := by
      unfold capacityQuantile
      rw [if_neg hk0.ne', if_neg hk1.ne]
      exact hgreat.csSup_eq
    refine ⟨q, hQ, hqR.1, le_antisymm hqR.2 ?_⟩
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ y in 𝓝 q, cdf d y < 1 - k := (hcont.tendsto q).eventually (gt_mem_nhds hlt)
    obtain ⟨y, hy1, hy2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi q ∈ 𝓝[>] q)).exists
    have : y ∈ R := ⟨le_trans hqR.1 (le_of_lt hy2), hy1.le⟩
    have := le_csSup hbdd this
    rw [← hq] at this
    exact absurd hy2 (not_lt.2 this)
  rcases hk.1.lt_or_eq with hk0 | hk0
  · rcases hk.2.lt_or_eq with hk1 | hk1
    · obtain ⟨q, hQ, hcq, hGq⟩ := hint hk0 hk1
      refine ⟨?_, fun h => absurd h hk0.ne', fun h => absurd h hk1.ne, fun _ =>
        ⟨q, hQ, hcq, hGq, hupper q hcq⟩, ?_⟩
      · rw [hQ, hupper q hcq, hIci, hGq]; ring_nf
      · intro _ v hv hGv
        unfold capacityQuantile
        rw [if_neg hk0.ne', if_neg hk1.ne]
        exact le_sSup ⟨v, hv, hGv, rfl⟩
    · subst hk1
      have hQ : capacityQuantile p d 1 = (p.c : EReal) := by
        unfold capacityQuantile; simp
      refine ⟨?_, fun h => absurd h one_ne_zero, fun _ => hQ, fun _ => ⟨p.c, hQ, le_refl _,
        by rw [cdf_below p.c d p.c le_rfl]; ring, hupper p.c le_rfl⟩, fun h => absurd h
        (lt_irrefl 1)⟩
      rw [hQ, hupper p.c le_rfl, hIci, cdf_below p.c d p.c le_rfl]; simp
  · subst hk0
    have hQ : capacityQuantile p d 0 = ⊤ := by unfold capacityQuantile; simp
    refine ⟨?_, fun _ => ⟨hQ, by rw [hQ, htop]⟩, fun h => absurd h zero_ne_one,
      fun h => absurd h (lt_irrefl 0), fun _ v _ _ => by rw [hQ]; exact le_top⟩
    rw [hQ, htop]; simp
