-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.one_set_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:40:12.088268+00:00
-- url     : https://prove2.me/submissions/9a66da01-56a0-4395-8e04-23b1ec6f2244

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_25.hex_8e.Def_BourgainUnion_Euclidean_AveragingModel
import Theorems.hex_7d.hex_28.Thm_BourgainUnion_Euclidean_Route_energy_bound
import Theorems.hex_74.hex_28.Thm_ConvexAlternative_exists_common_nonpos

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

lemma CA_os_cvx {X : Type*} (x y : X) (c : ℝ) (K : Set (X → H2)) (hK : Convex ℝ K) :
    ConvexOn ℝ K (fun F : X → H2 => ‖F x - F y‖ ^ 2 - c) := by
  have h1 : ConvexOn ℝ Set.univ (fun v : H2 => ‖v‖ ^ 2) := by
    have := (convexOn_univ_norm (E := H2)).pow (fun _ _ => norm_nonneg _) 2
    exact this
  have h2 := h1.comp_linearMap ((LinearMap.proj x : (X → H2) →ₗ[ℝ] H2) - LinearMap.proj y)
  have h3 := (h2.subset (Set.subset_univ K) hK).add_const (-c)
  refine h3.congr (fun F _ => ?_)
  simp [sub_eq_add_neg]

lemma CA_os_cont {X : Type*} (x y : X) (c : ℝ) :
    Continuous (fun F : X → H2 => ‖F x - F y‖ ^ 2 - c) := by
  fun_prop

/-- AM–GM step: condition (15) turns `I + 2J + sqrt(2πIJ)` into `t²I + s²J`. -/
lemma CA_os_amgm (t s I J : ℝ) (ht : 1 ≤ t) (hs2 : 2 ≤ s ^ 2)
    (hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2)) (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    I + 2 * J + Real.sqrt (2 * Real.pi * I * J) ≤ t ^ 2 * I + s ^ 2 * J := by
  set α := (t ^ 2 - 1) * I
  set β := (s ^ 2 - 2) * J
  have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
  have hα : 0 ≤ α := mul_nonneg ht2 hI
  have hβ : 0 ≤ β := mul_nonneg (by linarith) hJ
  have hIJ : 0 ≤ I * J := mul_nonneg hI hJ
  have key : 2 * Real.pi * I * J ≤ (α + β) ^ 2 := by
    have : α * β = ((t ^ 2 - 1) * (s ^ 2 - 2)) * (I * J) := by ring
    have h4 : (Real.pi / 2) * (I * J) ≤ α * β := by
      rw [this]; exact mul_le_mul_of_nonneg_right hts hIJ
    nlinarith [sq_nonneg (α - β)]
  have hsq : Real.sqrt (2 * Real.pi * I * J) ≤ α + β := by
    calc Real.sqrt (2 * Real.pi * I * J) ≤ Real.sqrt ((α + β) ^ 2) := Real.sqrt_le_sqrt key
      _ = α + β := Real.sqrt_sq (by linarith)
  have : α + β = (t ^ 2 - 1) * I + (s ^ 2 - 2) * J := rfl
  nlinarith

lemma CA_os_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 - c ^ 2 * b ^ 2 ≤ 0) : a ≤ c * b := by
  have : a ^ 2 ≤ (c * b) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ ha (mul_nonneg hc hb) (by norm_num)).1 this

lemma CA_os_dsum {X : Type*} [Fintype X] [DecidableEq X] (S T : Finset X) (h : X → X → ℝ) :
    (∑ x, ∑ y, if x ∈ S then (if y ∈ T then h x y else 0) else 0) = ∑ x ∈ S, ∑ y ∈ T, h x y := by
  have : ∀ x, (∑ y, if x ∈ S then (if y ∈ T then h x y else 0) else 0) =
      if x ∈ S then ∑ y ∈ T, h x y else 0 := by
    intro x; split_ifs
    · rw [← Finset.sum_filter]; simp
    · simp
  simp_rw [this]
  rw [← Finset.sum_filter]; simp

theorem solution {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hs2 : 2 ≤ s ^ 2)
    (hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2)) :
    PermitsExtensions (X := X) (fun _ B => IsEuclidean B) t s := by
  classical
  intro Y B hBY hEuc hne f hf
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨iso, hiso⟩ := hEuc
  set z : X → H2 := fun x => if h : x ∈ B then iso ⟨x, h⟩ else 0 with hzdef
  have hz : ∀ b ∈ B, ∀ b' ∈ B, dist (z b) (z b') = dist b b' := by
    intro b hb b' hb'
    simp only [z, dif_pos hb, dif_pos hb']
    rw [hiso.dist_eq]; rfl
  set A : Finset X := Finset.univ.filter (· ∈ Y \ B) with hAdef
  set Bf : Finset X := Finset.univ.filter (· ∈ B) with hBfdef
  have hAset : ((A : Finset X) : Set X) = Y \ B := by ext x; simp [A]
  have hBset : ((Bf : Finset X) : Set X) = B := by ext x; simp [Bf]
  have hmA : ∀ x, x ∈ A ↔ x ∈ Y \ B := fun x => by simp [A]
  have hmB : ∀ x, x ∈ Bf ↔ x ∈ B := fun x => by simp [Bf]
  have hAB : Disjoint A Bf := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact ((hmA x).1 hx).2 ((hmB x).1 hx')
  have hAne : A.Nonempty := ⟨a0, (hmA a0).2 ha0⟩
  set Hull : Set H2 := convexHull ℝ (f '' (Y \ B)) with hHull
  have hHullc : IsCompact Hull := ((Set.toFinite (Y \ B)).image f).isCompact_convexHull ℝ
  set Kp : X → Set H2 := fun x => if x ∈ Y \ B then {f x} else Hull with hKp
  set K : Set (X → H2) := Set.pi Set.univ Kp with hKdef
  have hKc : IsCompact K := isCompact_univ_pi (fun x => by
    simp only [Kp]; split_ifs
    · exact isCompact_singleton
    · exact hHullc)
  have hKcv : Convex ℝ K := convex_pi (fun x _ => by
    simp only [Kp]; split_ifs
    · exact convex_singleton _
    · exact convex_convexHull ℝ _)
  have hf0 : f a0 ∈ Hull := subset_convexHull ℝ _ ⟨a0, ha0, rfl⟩
  have hKne : K.Nonempty := by
    refine ⟨fun x => if x ∈ Y \ B then f x else f a0, fun x _ => ?_⟩
    simp only [Kp]; split_ifs <;> simp_all
  -- the constraint functions
  let G1 : X × X → (X → H2) → ℝ := fun p F => ‖F p.1 - F p.2‖ ^ 2 - t ^ 2 * dist p.1 p.2 ^ 2
  let G2 : X × X → (X → H2) → ℝ := fun p F => ‖F p.1 - F p.2‖ ^ 2 - s ^ 2 * dist p.1 p.2 ^ 2
  let g : X × X → (X → H2) → ℝ := fun p =>
    if p.1 ∈ B ∧ p.2 ∈ B then G1 p else if p.1 ∈ Y \ B ∧ p.2 ∈ B then G2 p else fun _ => 0
  have hgcont : ∀ p, ContinuousOn (g p) K := by
    intro p
    apply Continuous.continuousOn
    simp only [g]; split_ifs
    · exact CA_os_cont p.1 p.2 _
    · exact CA_os_cont p.1 p.2 _
    · exact continuous_const
  have hgcvx : ∀ p, ConvexOn ℝ K (g p) := by
    intro p
    simp only [g]; split_ifs
    · exact CA_os_cvx p.1 p.2 _ K hKcv
    · exact CA_os_cvx p.1 p.2 _ K hKcv
    · exact convexOn_const 0 hKcv
  -- the mixture hypothesis
  have hmix : ∀ w : X × X → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ F ∈ K, ∑ i, w i * g i F ≤ ε := by
    intro w hw0 _ ε hε
    set D0 : ℝ := ∑ a ∈ A, ∑ b ∈ Bf, dist a b ^ 2 with hD0
    have hD0nn : 0 ≤ D0 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    set ε' : ℝ := ε / (s ^ 2 * (D0 + 1)) with hε'
    have hs2pos : 0 < s ^ 2 := by nlinarith
    have hε'pos : 0 < ε' := div_pos hε (mul_pos hs2pos (by linarith))
    have hε'D0 : s ^ 2 * (ε' * D0) ≤ ε := by
      have : s ^ 2 * (ε' * D0) = ε * (D0 / (D0 + 1)) := by
        simp only [ε']; field_simp
      rw [this]
      have : D0 / (D0 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    set W : X → X → ℝ := fun x y => w (x, y) + w (y, x) with hW
    set c : X → X → ℝ := fun x y => w (x, y) + ε' with hc
    have hpos : ∀ b ∈ Bf, 0 < ∑ a ∈ A, c a b := by
      intro b _
      apply Finset.sum_pos (fun a _ => by simp only [c]; linarith [hw0 (a, b)]) hAne
    have hfA : LipOn 1 f ((A : Finset X) : Set X) := by rw [hAset]; exact hf
    obtain ⟨F, hFeq, hFhull, hFen⟩ := Route.energy_bound A Bf hAB hAne z
      (fun b hb b' hb' => hz b ((hmB b).1 hb) b' ((hmB b').1 hb'))
      W (fun x y => by simp only [W]; linarith [hw0 (x, y), hw0 (y, x)])
      (fun x y => by simp only [W]; ring)
      c (fun x y => by simp only [c]; linarith [hw0 (x, y)]) hpos f hfA
    set F' : X → H2 := fun x => if x ∈ Y \ B then f x else if x ∈ B then F x else f a0 with hF'
    have hF'K : F' ∈ K := by
      intro x _
      simp only [Kp, F']
      by_cases h1 : x ∈ Y \ B
      · simp [h1]
      · simp only [if_neg h1]
        by_cases h2 : x ∈ B
        · simp only [if_pos h2]
          have := hFhull x ((hmB x).2 h2)
          rwa [hAset] at this
        · simp only [if_neg h2]; exact hf0
    have hF'A : ∀ a ∈ A, F' a = F a := by
      intro a ha
      have h1 := (hmA a).1 ha
      simp only [F', if_pos h1]
      exact (hFeq (show a ∈ ((A : Finset X) : Set X) from ha)).symm
    have hF'B : ∀ b ∈ Bf, F' b = F b := by
      intro b hb
      have h2 := (hmB b).1 hb
      have h1 : b ∉ Y \ B := fun h => h.2 h2
      simp only [F', if_neg h1, if_pos h2]
    refine ⟨F', hF'K, ?_⟩
    -- rewrite the mixture as two finite double sums
    set NF : X → X → ℝ := fun x y => ‖F x - F y‖ ^ 2 with hNF
    have hsplit : ∑ i, w i * g i F' =
        (∑ b ∈ Bf, ∑ b' ∈ Bf, w (b, b') * (NF b b' - t ^ 2 * dist b b' ^ 2)) +
        (∑ a ∈ A, ∑ b ∈ Bf, w (a, b) * (NF a b - s ^ 2 * dist a b ^ 2)) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x y, w (x, y) * g (x, y) F' =
          (if x ∈ Bf then (if y ∈ Bf then w (x, y) * (NF x y - t ^ 2 * dist x y ^ 2) else 0)
            else 0) +
          (if x ∈ A then (if y ∈ Bf then w (x, y) * (NF x y - s ^ 2 * dist x y ^ 2) else 0)
            else 0) := by
        intro x y
        by_cases hx : x ∈ B
        · have hxA : x ∉ A := fun h => ((hmA x).1 h).2 hx
          by_cases hy : y ∈ B
          · simp only [g, G1, if_pos (And.intro hx hy), (hmB x).2 hx, (hmB y).2 hy, if_true,
              if_neg hxA, add_zero, NF, hF'B x ((hmB x).2 hx), hF'B y ((hmB y).2 hy)]
          · have hyB : y ∉ Bf := fun h => hy ((hmB y).1 h)
            simp only [g, hx, hy, and_false, if_false, false_and, if_neg hyB, ite_self,
              mul_zero, add_zero]
        · have hxB : x ∉ Bf := fun h => hx ((hmB x).1 h)
          by_cases hxA : x ∈ Y \ B
          · by_cases hy : y ∈ B
            · simp only [g, G2, hx, false_and, if_false, if_pos (And.intro hxA hy), if_neg hxB,
                zero_add, (hmA x).2 hxA, (hmB y).2 hy, if_true, NF,
                hF'A x ((hmA x).2 hxA), hF'B y ((hmB y).2 hy)]
            · have hyB : y ∉ Bf := fun h => hy ((hmB y).1 h)
              simp only [g, hx, hy, false_and, and_false, if_false, if_neg hxB, if_neg hyB,
                ite_self, mul_zero, add_zero]
          · have hxA' : x ∉ A := fun h => hxA ((hmA x).1 h)
            simp only [g, hx, hxA, false_and, if_false, if_neg hxB, if_neg hxA', mul_zero,
              add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [CA_os_dsum, CA_os_dsum]
    -- the energy bound rewritten
    set SB := ∑ b ∈ Bf, ∑ b' ∈ Bf, w (b, b') * NF b b'
    set SBd := ∑ b ∈ Bf, ∑ b' ∈ Bf, w (b, b') * dist b b' ^ 2
    set SC := ∑ a ∈ A, ∑ b ∈ Bf, w (a, b) * NF a b
    set SCd := ∑ a ∈ A, ∑ b ∈ Bf, w (a, b) * dist a b ^ 2
    set Q := ∑ a ∈ A, ∑ b ∈ Bf, NF a b
    have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hSBd : 0 ≤ SBd := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => mul_nonneg (hw0 _) (sq_nonneg _)))
    have hSCd : 0 ≤ SCd := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => mul_nonneg (hw0 _) (sq_nonneg _)))
    have hsymm : ∀ (φ : X → X → ℝ), (∀ x y, φ x y = φ y x) →
        (1/2) * ∑ b ∈ Bf, ∑ b' ∈ Bf, W b b' * φ b b' = ∑ b ∈ Bf, ∑ b' ∈ Bf, w (b, b') * φ b b' := by
      intro φ hφ
      simp only [W, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun b b' => w (b', b) * φ b b')]
      have : ∑ y ∈ Bf, ∑ x ∈ Bf, w (y, x) * φ x y = ∑ y ∈ Bf, ∑ x ∈ Bf, w (y, x) * φ y x := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by rw [hφ]))
      rw [this]; ring
    have hE1 : (1/2) * ∑ b ∈ Bf, ∑ b' ∈ Bf, W b b' * ‖F b - F b'‖ ^ 2 = SB :=
      hsymm (fun x y => ‖F x - F y‖ ^ 2) (fun x y => by rw [norm_sub_rev])
    have hI : (1/2) * ∑ b ∈ Bf, ∑ b' ∈ Bf, W b b' * dist b b' ^ 2 = SBd :=
      hsymm (fun x y => dist x y ^ 2) (fun x y => by rw [dist_comm])
    have hE2 : ∑ a ∈ A, ∑ b ∈ Bf, c a b * ‖F a - F b‖ ^ 2 = SC + ε' * Q := by
      simp only [c, add_mul, Finset.sum_add_distrib, Finset.mul_sum, SC, Q, NF]
    have hJ : ∑ a ∈ A, ∑ b ∈ Bf, c a b * dist a b ^ 2 = SCd + ε' * D0 := by
      simp only [c, add_mul, Finset.sum_add_distrib, Finset.mul_sum, SCd, D0]
    rw [hE1, hE2, hI, hJ] at hFen
    have hamgm := CA_os_amgm t s SBd (SCd + ε' * D0) ht hs2 hts hSBd
      (by have := mul_nonneg hε'pos.le hD0nn; linarith)
    have hmain : SB + SC ≤ t ^ 2 * SBd + s ^ 2 * (SCd + ε' * D0) := by
      have := mul_nonneg hε'pos.le hQ
      have h3 : Real.sqrt (2 * Real.pi * SBd * (SCd + ε' * D0)) =
          Real.sqrt (2 * Real.pi * SBd * (SCd + ε' * D0)) := rfl
      linarith
    rw [hsplit]
    have e1 : ∑ b ∈ Bf, ∑ b' ∈ Bf, w (b, b') * (NF b b' - t ^ 2 * dist b b' ^ 2) =
        SB - t ^ 2 * SBd := by
      simp only [SB, SBd, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have e2 : ∑ a ∈ A, ∑ b ∈ Bf, w (a, b) * (NF a b - s ^ 2 * dist a b ^ 2) =
        SC - s ^ 2 * SCd := by
      simp only [SC, SCd, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [e1, e2]
    nlinarith
  obtain ⟨F, hFK, hFg⟩ := ConvexAlternative.exists_common_nonpos K hKc hKcv hKne g hgcont hgcvx hmix
  have hFval : ∀ x, F x ∈ Kp x := fun x => hFK x (Set.mem_univ x)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have := hFval x
    simp only [Kp, if_pos hx] at this
    exact this
  · intro x hx y hy
    have := hFg (x, y)
    simp only [g, G1, if_pos (And.intro hx hy)] at this
    rw [dist_eq_norm]
    exact CA_os_sq_le (norm_nonneg _) dist_nonneg (by linarith) (by linarith)
  · intro a ha b hb
    have := hFg (a, b)
    have hna : ¬ (a ∈ B ∧ b ∈ B) := fun h => ha.2 h.1
    simp only [g, G2, if_neg hna, if_pos (And.intro ha hb)] at this
    rw [dist_eq_norm]
    exact CA_os_sq_le (norm_nonneg _) dist_nonneg (by linarith) (by linarith)
  · rintro _ ⟨x, hx, rfl⟩
    have := hFval x
    by_cases h : x ∈ Y \ B
    · simp only [Kp, if_pos h, Set.mem_singleton_iff] at this
      rw [this]; exact subset_convexHull ℝ _ ⟨x, h, rfl⟩
    · simp only [Kp, if_neg h] at this
      exact this
