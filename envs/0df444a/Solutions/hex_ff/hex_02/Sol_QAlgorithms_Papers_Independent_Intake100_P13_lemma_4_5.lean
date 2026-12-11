-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P13.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:16:20.392608+00:00
-- url     : https://prove2.me/submissions/bbd9eeed-6c37-4af3-95a4-002370301542

import Definitions.hex_55.hex_f9.Def_QAlgorithms_Papers_Independent_Intake100_P13

namespace QAlgorithms.Papers.Independent.Intake100.P13

open Set Filter Topology Bornology
open scoped Pointwise

noncomputable section

universe u v w

section DualGeometry

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

variable [LocallyConvexSpace ℝ V] [T2Space V]

theorem lemma_4_5
    (C : Set (WeakDual ℝ V)) (hClosed : IsClosed C) (hConvex : Convex ℝ C) :
    (Bornology.IsVonNBounded ℝ C ↔ boundedBelowDirections C = Set.univ) ∧
    (boundedBelowDirections C = Set.univ ↔ Absorbent ℝ (dualPolar C)) := by
  have hbd : ∀ x : V, ((⊥ : EReal) < evalInf C x) ↔ ∃ M : ℝ, ∀ f ∈ C, -M ≤ f x := by
    intro x
    constructor
    · intro h
      have h2 : ∃ M : ℝ, (⊥ : EReal) < (M : EReal) ∧ (M : EReal) < evalInf C x := by
        have := (EReal.lt_iff_exists_real_btwn).mp h
        exact this
      obtain ⟨M, _h1, h2⟩ := h2
      refine ⟨-M, fun f hf => ?_⟩
      have hmem : ((f x : ℝ) : EReal) ∈ (fun g : WeakDual ℝ V => (g x : EReal)) '' C :=
        ⟨f, hf, rfl⟩
      have hle : evalInf C x ≤ ((f x : ℝ) : EReal) := by
        unfold evalInf
        exact sInf_le hmem
      have hlt : ((M : ℝ) : EReal) < ((f x : ℝ) : EReal) := lt_of_lt_of_le h2 hle
      have hlt' : M < f x := by exact_mod_cast hlt
      linarith
    · rintro ⟨M, hM⟩
      have hle : ((-(M:ℝ) : ℝ) : EReal) ≤ evalInf C x := by
        unfold evalInf
        apply le_sInf
        rintro y ⟨f, hf, rfl⟩
        rw [EReal.coe_le_coe_iff]
        exact hM f hf
      have hlt : (⊥ : EReal) < ((-(M:ℝ) : ℝ) : EReal) := EReal.bot_lt_coe _
      exact lt_of_lt_of_le hlt hle
  have hB : boundedBelowDirections C = Set.univ ↔ ∀ x : V, ∃ M : ℝ, ∀ f ∈ C, -M ≤ f x := by
    constructor
    · intro h x
      have hx : x ∈ boundedBelowDirections C := by rw [h]; exact mem_univ x
      exact (hbd x).mp hx
    · intro h
      ext x
      simp only [boundedBelowDirections, mem_setOf_eq, mem_univ, iff_true]
      exact (hbd x).mpr (h x)
  -- finite-cylinder nbhds of 0 in WeakDual, both directions
  have hcyl_nhds : ∀ (S : Finset V) (ε : ℝ), 0 < ε →
      {f : WeakDual ℝ V | ∀ x ∈ S, |f x| < ε} ∈ 𝓝 (0 : WeakDual ℝ V) := by
    intro S ε hε
    have hpre : ∀ x ∈ S, (fun f : WeakDual ℝ V => f x) ⁻¹' (Metric.ball (0:ℝ) ε) ∈ 𝓝 (0 : WeakDual ℝ V) := by
      intro x _
      have hc : Continuous (fun f : WeakDual ℝ V => f x) := WeakDual.eval_continuous x
      have h0 : ((0 : WeakDual ℝ V) x) = 0 := by
        show (0 : V →L[ℝ] ℝ) x = 0
        simp
      have hct : ContinuousAt (fun f : WeakDual ℝ V => f x) 0 := hc.continuousAt
      have h := hct.preimage_mem_nhds (Metric.ball_mem_nhds (((0 : WeakDual ℝ V) x)) hε)
      rwa [h0, Metric.ball] at h
    have hfin : (⋂ x ∈ S, (fun f : WeakDual ℝ V => f x) ⁻¹' (Metric.ball (0:ℝ) ε)) ∈ 𝓝 (0 : WeakDual ℝ V) :=
      (Filter.biInter_finset_mem S).mpr hpre
    have heq : (⋂ x ∈ S, (fun f : WeakDual ℝ V => f x) ⁻¹' (Metric.ball (0:ℝ) ε))
        = {f : WeakDual ℝ V | ∀ x ∈ S, |f x| < ε} := by
      ext f
      constructor
      · intro h x hx
        have := h
        simp only [mem_iInter, mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at this
        exact this x hx
      · intro h
        simp only [mem_iInter, mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact h
    rwa [heq] at hfin
  have hcyl_sub : ∀ U : Set (WeakDual ℝ V), U ∈ 𝓝 (0 : WeakDual ℝ V) →
      ∃ S : Finset V, ∃ ε : ℝ, 0 < ε ∧ {f : WeakDual ℝ V | ∀ x ∈ S, |f x| < ε} ⊆ U := by
    intro U hU
    have hU' : U ∈ Filter.comap (fun f : WeakDual ℝ V => fun x : V => f x) (𝓝 (0 : V → ℝ)) := by
      have h2 : U ∈ @nhds _ (TopologicalSpace.induced (fun f : WeakDual ℝ V => fun x : V => f x) Pi.topologicalSpace) 0 := hU
      rwa [nhds_induced] at h2
    obtain ⟨W, hW, hUW⟩ := Filter.mem_comap.mp hU'
    rw [nhds_pi] at hW
    have hbasis : (Filter.pi fun _ : V => 𝓝 (0:ℝ)).HasBasis
        (fun Ik : Set V × ℝ => Ik.1.Finite ∧ 0 < Ik.2)
        (fun Ik => Ik.1.pi (fun _ => Metric.ball (0:ℝ) Ik.2)) :=
      Filter.HasBasis.pi_self (Metric.nhds_basis_ball (x := (0:ℝ)))
    obtain ⟨⟨S', ε⟩, ⟨hfin, hε⟩, hsub⟩ := hbasis.mem_iff.mp hW
    haveI : Fintype S' := hfin.fintype
    refine ⟨S'.toFinset, ε, hε, ?_⟩
    intro f hf
    apply hUW
    apply hsub
    intro x hx
    simp only [Set.mem_pi, Pi.zero_apply]
    have hfx : |f x| < ε := hf x (by simpa using hx)
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hfx
  -- uniform bound equivalence
  have hvn : Bornology.IsVonNBounded ℝ C ↔ ∀ x : V, ∃ M : ℝ, ∀ f ∈ C, |f x| ≤ M := by
    constructor
    · intro hbdd x
      have hmem : {g : WeakDual ℝ V | |g x| < 1} ∈ 𝓝 (0 : WeakDual ℝ V) := by
        have h := hcyl_nhds {x} 1 one_pos
        simpa using h
      have habs := hbdd hmem
      have hev := (Filter.Eventually.and habs.eventually (eventually_cobounded_le_norm (1:ℝ)))
      obtain ⟨a, haC, ha1⟩ := hev.exists
      refine ⟨|a|, fun f hf => ?_⟩
      obtain ⟨g, hg, hfg⟩ := haC hf
      have hg1 : |g x| < 1 := hg
      have hfx : f x = a * (g x) := by
        conv_lhs => rw [← hfg]
        show (a • g) x = a * (g x)
        have h2 : (a • g) x = a • (g x) := rfl
        rw [h2, smul_eq_mul]
      rw [hfx, abs_mul]
      have ha1' : (1:ℝ) ≤ |a| := by
        have := ha1
        rwa [Real.norm_eq_abs] at this
      have : |a| * |g x| ≤ |a| := by
        calc |a| * |g x| ≤ |a| * 1 := by
              apply mul_le_mul_of_nonneg_left (le_of_lt hg1) (abs_nonneg a)
          _ = |a| := mul_one _
      exact this
    · intro hbound U hU
      obtain ⟨S, ε, hε, hsub⟩ := hcyl_sub U hU
      -- choose M_x for each x
      have hM : ∀ x : V, ∃ M : ℝ, ∀ f ∈ C, |f x| ≤ M := hbound
      choose Mf hMf using hM
      set K : ℝ := ∑ x ∈ S, |Mf x| with hK
      have hKnn : 0 ≤ K := Finset.sum_nonneg fun x _ => abs_nonneg _
      set A : ℝ := (K + 1) / ε with hA
      have hApos : 0 < A := div_pos (by linarith) hε
      have hev : ∀ᶠ a in Bornology.cobounded ℝ, A ≤ ‖a‖ := eventually_cobounded_le_norm A
      refine hev.mono fun a ha => ?_
      have ha_abs : A ≤ |a| := by rwa [Real.norm_eq_abs] at ha
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at ha_abs
        linarith
      intro f hf
      have hfbound : ∀ x ∈ S, |f x| ≤ K := by
        intro x hx
        have h1 : |f x| ≤ Mf x := hMf x f hf
        have h2 : Mf x ≤ K := by
          have hle : |Mf x| ≤ K := by
            rw [hK]
            exact Finset.single_le_sum (fun y _ => abs_nonneg (Mf y)) hx
          exact le_trans (le_abs_self _) hle
        exact le_trans h1 h2
      refine ⟨a⁻¹ • f, ?_, ?_⟩
      · apply hsub
        intro x hx
        have hfx : |(a⁻¹ • f) x| = |a|⁻¹ * |f x| := by
          have h2 : (a⁻¹ • f) x = a⁻¹ • (f x) := rfl
          rw [h2, smul_eq_mul, abs_mul, abs_inv]
        rw [hfx]
        have hKx : |f x| ≤ K := hfbound x hx
        have hprod : |a|⁻¹ * |f x| ≤ |a|⁻¹ * K := by
          apply mul_le_mul_of_nonneg_left hKx (inv_nonneg.mpr (abs_nonneg a))
        have hleA : |a|⁻¹ ≤ A⁻¹ := by
          exact inv_anti₀ hApos ha_abs
        have hprod2 : |a|⁻¹ * K ≤ A⁻¹ * K := by
          apply mul_le_mul_of_nonneg_right hleA hKnn
        have hlt : A⁻¹ * K < ε := by
          rw [hA, inv_div]
          have hε0 : ε ≠ 0 := ne_of_gt hε
          have hK1 : (0:ℝ) < K + 1 := by linarith
          rw [div_mul_eq_mul_div]
          rw [div_lt_iff₀ hK1]
          calc ε * K < ε * (K + 1) := mul_lt_mul_of_pos_left (by linarith) hε
            _ = ε * (K + 1) := rfl
        exact lt_of_le_of_lt (le_trans hprod hprod2) hlt
      · show a • (a⁻¹ • f) = f
        rw [smul_inv_smul₀ ha0]
  -- combine lower bounds to absolute bounds
  have habs_of_lower : (∀ x : V, ∃ M : ℝ, ∀ f ∈ C, -M ≤ f x) → ∀ x : V, ∃ M : ℝ, ∀ f ∈ C, |f x| ≤ M := by
    intro h x
    obtain ⟨M1, h1⟩ := h x
    obtain ⟨M2, h2⟩ := h (-x)
    refine ⟨|M1| + |M2|, fun f hf => ?_⟩
    have hle1 : -M1 ≤ f x := h1 f hf
    have hle2 : -M2 ≤ f (-x) := h2 f hf
    simp only [map_neg] at hle2
    rw [abs_le]
    constructor
    · have hle : M1 ≤ |M1| := le_abs_self _
      have h2nn : 0 ≤ |M2| := abs_nonneg _
      linarith
    · have hup : f x ≤ M2 := by linarith
      have : M2 ≤ |M2| := le_abs_self _
      linarith [abs_nonneg M1]
  constructor
  · constructor
    · intro hbdd
      rw [hB]
      intro x
      obtain ⟨M, hM⟩ := (hvn.mp hbdd) x
      exact ⟨M, fun f hf => by have := hM f hf; rw [abs_le] at this; exact this.1⟩
    · intro hBeq
      rw [hB] at hBeq
      exact hvn.mpr (habs_of_lower hBeq)
  · constructor
    · intro hBeq
      rw [hB] at hBeq
      have habsb := habs_of_lower hBeq
      rw [absorbent_iff_inv_smul]
      intro x
      obtain ⟨K, hK⟩ := habsb x
      set K' : ℝ := |K| + 1 with hK'
      have hK'pos : 0 < K' := by positivity
      have hbound' : ∀ f ∈ C, |f x| ≤ K' := fun f hf => le_trans (hK f hf) (by
        have := le_abs_self K
        simp [hK']; linarith [abs_nonneg K])
      have hev : ∀ᶠ c in Bornology.cobounded ℝ, K' ≤ ‖c‖ := eventually_cobounded_le_norm K'
      refine hev.mono fun c hc => ?_
      have hcabs : K' ≤ |c| := by rwa [Real.norm_eq_abs] at hc
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hcabs; linarith
      intro f hf
      -- goal: f (c⁻¹ • x) bound after unfolding dualPolar
      have hfx : f (c⁻¹ • x) = c⁻¹ * (f x) := by
        simp [map_smul, smul_eq_mul]
      rw [hfx, abs_mul, abs_inv]
      have hprod : |c|⁻¹ * |f x| ≤ |c|⁻¹ * K' := by
        apply mul_le_mul_of_nonneg_left (hbound' f hf) (inv_nonneg.mpr (abs_nonneg c))
      have hle : |c|⁻¹ ≤ K'⁻¹ := inv_anti₀ hK'pos hcabs
      have hprod2 : |c|⁻¹ * K' ≤ K'⁻¹ * K' := mul_le_mul_of_nonneg_right hle (le_of_lt hK'pos)
      have heq : K'⁻¹ * K' = 1 := inv_mul_cancel₀ (ne_of_gt hK'pos)
      exact le_trans (le_trans hprod hprod2) (le_of_eq heq)
    · intro habsorb
      rw [hB]
      intro x
      have h := (absorbent_iff_inv_smul.mp habsorb) x
      have hev := Filter.Eventually.and h (eventually_cobounded_le_norm (1:ℝ))
      obtain ⟨c, hcpol, hc1⟩ := hev.exists
      have hcabs : (1:ℝ) ≤ |c| := by rwa [Real.norm_eq_abs] at hc1
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hcabs; norm_num at hcabs
      refine ⟨|c|, fun f hf => ?_⟩
      have hmem := hcpol f hf
      -- hmem : |f (c⁻¹ • x)| ≤ 1  (dualPolar unfolds)
      have hfx : f (c⁻¹ • x) = c⁻¹ * (f x) := by simp [map_smul, smul_eq_mul]
      rw [hfx, abs_mul, abs_inv] at hmem
      have hlow : -(1:ℝ) ≤ |c|⁻¹ * (f x) := by
        have := neg_abs_le ((|c|⁻¹) * (f x))
        -- from |c⁻¹ * f x| ≤ 1 and |c⁻¹ * f x| = |c|⁻¹ * |f x| ; derive lower bound directly:
        have h2 : |(|c|⁻¹) * (f x)| ≤ 1 := by
          have heq2 : |(|c|⁻¹) * (f x)| = |c|⁻¹ * |f x| := by rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg c))]
          rw [heq2]; exact hmem
        have h3 := (abs_le.mp h2).1
        -- |c|⁻¹ * f x  (signed) : note above is | |c|⁻¹ * f x|
        have h4 : |c|⁻¹ * (f x) = (|c|⁻¹) * (f x) := rfl
        simpa [abs_mul, abs_inv] using h3
      -- multiply by |c|
      have hmul : |c| * (-(1:ℝ)) ≤ |c| * (|c|⁻¹ * (f x)) := by
        apply mul_le_mul_of_nonneg_left hlow (abs_nonneg c)
      have hrewrite : |c| * (|c|⁻¹ * (f x)) = f x := by
        have hne : (|c| : ℝ) ≠ 0 := abs_ne_zero.mpr hc0
        field_simp
      rw [hrewrite] at hmul
      simpa using hmul

end DualGeometry

end

end QAlgorithms.Papers.Independent.Intake100.P13

universe u_131

open Topology

theorem solution
    {V : Type u_131} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (C : Set (WeakDual ℝ V)) (hClosed : IsClosed C) (hConvex : Convex ℝ C) :
    (Bornology.IsVonNBounded ℝ C ↔ QAlgorithms.Papers.Independent.Intake100.P13.boundedBelowDirections C = Set.univ) ∧
    (QAlgorithms.Papers.Independent.Intake100.P13.boundedBelowDirections C = Set.univ ↔ Absorbent ℝ (QAlgorithms.Papers.Independent.Intake100.P13.dualPolar C)) :=
  QAlgorithms.Papers.Independent.Intake100.P13.lemma_4_5 C hClosed hConvex
