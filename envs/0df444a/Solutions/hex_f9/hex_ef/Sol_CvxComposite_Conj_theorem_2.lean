-- Prove2me | solution 1 for CvxComposite.Conj.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:10:22.652665+00:00
-- url     : https://prove2.me/submissions/44ef7e83-b229-41fe-957c-3d3566ffaddb

import Mathlib
import Definitions.hex_37.hex_79.Def_CvxComposite_Conj_Setting
open scoped InnerProductSpace Pointwise

open CvxComposite
open CvxComposite.Conj

open MoreauProx.Characterization

/-- Theorem 2, p. 5: conjugacy of a sum and infimal convolution.
The closure identity carries the hypothesis `dom (cl f) ∩ dom (cl g) ≠ ∅`: with the paper's
`cl` = lower semicontinuous hull (p. 4) the printed identity fails when `cl f + cl g ≡ +∞`
(e.g. `f`, `g` the indicators of `{x₂ ≥ exp x₁}` and `{x₂ ≤ 0}` in `ℝ²`: the left side is `−∞` everywhere, the
right side is `+∞` on `{x₁ < 0}`); the cited [47, Thm 16.4] uses Rockafellar's closure, which
is the constant `−∞` for an improper function. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f g : E → EReal)
    (hf : IsProperConvex f) (hg : IsProperConvex g) :
    ((effDom (lscHull f) ∩ effDom (lscHull g)).Nonempty →
      conj (fun x => lscHull f x + lscHull g x) =
        lscHull (infConv (conj f) (conj g))) ∧
    ((intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (effDom g)).Nonempty →
      ∀ y : E, conj (fun x => f x + g x) y = infConv (conj f) (conj g) y ∧
        ∃ u : E, infConv (conj f) (conj g) y = conj f u + conj g (y - u)) := by
          have lemA : ∀ (L : Submodule ℝ E) (C : Set E) (φ : E → ℝ), C ⊆ L → (∃ ε > 0, ∀ z ∈ L, ‖z‖ < ε → z ∈ C) → ConvexOn ℝ C φ → ∃ w : E, ∀ z ∈ C, φ 0 + ⟪z, w⟫_ℝ ≤ φ z := by
            intro L C φ hCL hball hφ
            obtain ⟨ε, hε, hb⟩ := hball
            set C' : Set L := L.subtype ⁻¹' C with hC'
            have hφ' : ConvexOn ℝ C' (φ ∘ L.subtype) := hφ.comp_linearMap L.subtype
            have h0 : (0 : L) ∈ interior C' := by
              rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
              refine ⟨ε, hε, fun z hz => ?_⟩
              have : ‖(z : E)‖ < ε := by simpa using hz
              exact hb z z.2 this
            have hcont : ContinuousOn (φ ∘ L.subtype) (interior C') := hφ'.continuousOn_interior
            set S : Set (L × ℝ) := {p | p.1 ∈ interior C' ∧ (φ ∘ L.subtype) p.1 < p.2} with hS
            have hSopen : IsOpen S := by
              have := ContinuousOn.isOpen_inter_preimage (f := fun p : L × ℝ => p.2 - (φ ∘ L.subtype) p.1)
                (s := interior C' ×ˢ Set.univ) (t := Set.Ioi 0)
                (continuous_snd.continuousOn.sub (hcont.comp continuous_fst.continuousOn
                  (fun p hp => hp.1))) (isOpen_interior.prod isOpen_univ) isOpen_Ioi
              convert this using 1
              ext p; simp [hS, sub_pos]
            have hSconv : Convex ℝ S := by
              intro p hp q hq a b ha hb hab
              refine ⟨hφ'.1.interior hp.1 hq.1 ha hb hab, ?_⟩
              have h1 := hφ'.2 (interior_subset hp.1) (interior_subset hq.1) ha hb hab
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
              have hp2 := hp.2
              have hq2 := hq.2
              rcases ha.eq_or_lt with ha0 | ha0
              · subst ha0; simp at hab; subst hab; simpa using hq2
              · nlinarith [mul_lt_mul_of_pos_left hp2 ha0, mul_le_mul_of_nonneg_left hq2.le hb]
            have hnot : ((0 : L), φ 0) ∉ S := by
              rintro ⟨_, h⟩; simp at h
            obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hnot
            have hfe : ∀ (z : L) (r : ℝ), f (z, r) = f (z, 0) + r * f (0, 1) := by
              intro z r
              have : ((z, r) : L × ℝ) = (z, 0) + r • ((0 : L), (1 : ℝ)) := by ext <;> simp
              rw [this, map_add, map_smul, smul_eq_mul]
            set s := f (0, 1)
            have hf0 : f ((0 : L), (0 : ℝ)) = 0 := by
              have : ((0 : L), (0 : ℝ)) = 0 := rfl
              rw [this, map_zero]
            have hs : s < 0 := by
              have := hf ((0 : L), φ 0 + 1) ⟨h0, by simp⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              nlinarith
            have hint : ∀ z ∈ interior C', φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              by_contra hlt
              push_neg at hlt
              have := hf (z, φ 0 + f (z, 0) / (-s)) ⟨hz, by simpa using hlt⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              have : f (z, 0) / (-s) * s = - f (z, 0) := by field_simp; rw [mul_div_assoc, div_self hs.ne, mul_one]
              nlinarith
            have hall : ∀ z ∈ C', φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              have hmem : (1/2 : ℝ) • z ∈ interior C' := by
                apply hφ'.1.openSegment_interior_self_subset_interior h0 hz
                refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by simp⟩
              have h1 := hint _ hmem
              have h2 := hφ'.2 (interior_subset h0) hz (show (0:ℝ) ≤ 1/2 by norm_num)
                (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
              simp only [smul_zero, zero_add, smul_eq_mul, Function.comp] at h2
              have h3 : f ((1/2 : ℝ) • z, 0) = (1/2) * f (z, 0) := by
                have : (((1/2 : ℝ) • z, (0:ℝ)) : L × ℝ) = (1/2 : ℝ) • (z, 0) := by ext <;> simp
                rw [this, map_smul, smul_eq_mul]
              rw [h3] at h1
              have : (1/2 : ℝ) * f (z, 0) / (-s) = (1/2) * (f (z, 0) / (-s)) := by ring
              simp at h1 h2
              linarith
            set ℓ : L →L[ℝ] ℝ := (-s)⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ L ℝ))
            refine ⟨((InnerProductSpace.toDual ℝ L).symm ℓ : E), fun z hz => ?_⟩
            have := hall ⟨z, hCL hz⟩ hz
            have hin : ⟪z, ((InnerProductSpace.toDual ℝ L).symm ℓ : E)⟫_ℝ = f (⟨z, hCL hz⟩, 0) / (-s) := by
              have e1 : ⟪z, ((InnerProductSpace.toDual ℝ L).symm ℓ : E)⟫_ℝ =
                  ⟪(⟨z, hCL hz⟩ : L), (InnerProductSpace.toDual ℝ L).symm ℓ⟫_ℝ := rfl
              rw [e1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
              simp [ℓ, div_eq_inv_mul]
            rw [hin]; simpa using this
          have lemH1 : ∀ (ψ : E → EReal) (v : E) (c : EReal), (∀ z, ((⟪z, v⟫_ℝ : ℝ) : EReal) - c ≤ ψ z) → ∀ z, ((⟪z, v⟫_ℝ : ℝ) : EReal) - c ≤ lscHull ψ z := by
            intro ψ v c hψ z
            unfold lscHull
            apply le_iInf₂
            rintro α ⟨u, hu, hα⟩
            have hcont : Filter.Tendsto (fun k => ((⟪u k, v⟫_ℝ : ℝ) : EReal)) Filter.atTop (nhds ((⟪z, v⟫_ℝ : ℝ) : EReal)) :=
              (continuous_coe_real_ereal.tendsto _).comp
                (((continuous_id.inner continuous_const).tendsto z).comp hu)
            induction c using EReal.rec with
            | bot =>
              have h1 : ∀ k, ψ (u k) = ⊤ := fun k => by
                have := hψ (u k); simpa using this
              have : α = ⊤ := by
                have : Filter.Tendsto (fun k => ψ (u k)) Filter.atTop (nhds ⊤) := by simp [h1]
                exact tendsto_nhds_unique hα this
              simp [this]
            | top => simp
            | coe c =>
              have h2 : Filter.Tendsto (fun k => ((⟪u k, v⟫_ℝ : ℝ) : EReal) - (c : EReal)) Filter.atTop
                  (nhds (((⟪z, v⟫_ℝ : ℝ) : EReal) - (c : EReal))) := by
                have : Continuous (fun r : ℝ => ((r : ℝ) : EReal) - (c : EReal)) := by
                  have : (fun r : ℝ => ((r : ℝ) : EReal) - (c : EReal)) = fun r => ((r - c : ℝ) : EReal) := by
                    funext r; rfl
                  rw [this]; exact continuous_coe_real_ereal.comp (continuous_id.sub continuous_const)
                exact (this.tendsto _).comp (((continuous_id.inner continuous_const).tendsto z).comp hu)
              exact le_of_tendsto_of_tendsto' h2 hα (fun k => hψ (u k))
          have lemS : ∀ (ψ : E → EReal), Convex ℝ {p : E × ℝ | ψ p.1 < p.2} → (∃ x0 : E, ∃ c0 : ℝ, ∀ z, ((⟪z, x0⟫_ℝ - c0 : ℝ) : EReal) ≤ ψ z) → ∀ (y : E) (t : ℝ), (t : EReal) < lscHull ψ y → ∃ x : E, ∃ c : ℝ, (∀ z, ((⟪z, x⟫_ℝ - c : ℝ) : EReal) ≤ ψ z) ∧ t < ⟪y, x⟫_ℝ - c := by
            intro ψ hconv hmin y t hyt
            obtain ⟨x0, c0, hx0⟩ := hmin
            set S : Set (E × ℝ) := {p : E × ℝ | ψ p.1 < p.2} with hSdef
            have hnot : (y, t) ∉ closure S := by
              intro hmem
              obtain ⟨q, hqS, hq⟩ := mem_closure_iff_seq_limit.mp hmem
              obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ (X := EReal)).tendsto_subseq
                (x := fun n => ψ (q n).1) (fun n => Set.mem_univ _)
              have h1 : lscHull ψ y ≤ a := by
                unfold lscHull
                apply iInf₂_le a
                refine ⟨fun k => (q (φ k)).1, ?_, ha⟩
                exact ((continuous_fst.tendsto _).comp hq).comp hφ.tendsto_atTop
              have h2 : a ≤ t := by
                have : Filter.Tendsto (fun k => (((q (φ k)).2 : ℝ) : EReal)) Filter.atTop (nhds ((t : ℝ) : EReal)) :=
                  (continuous_coe_real_ereal.tendsto _).comp
                    (((continuous_snd.tendsto _).comp hq).comp hφ.tendsto_atTop)
                exact le_of_tendsto_of_tendsto' ha this (fun k => (hqS (φ k)).le)
              exact absurd (h1.trans h2) (not_le.mpr hyt)
            obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hconv.closure isClosed_closure hnot
            have hfe : ∀ (z : E) (r : ℝ), f (z, r) = f (z, 0) + r * f (0, 1) := by
              intro z r
              have : ((z, r) : E × ℝ) = (z, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
              rw [this, map_add, map_smul, smul_eq_mul]
            set s := f (0, 1)
            set v : E := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
            have hv : ∀ z, f (z, 0) = ⟪v, z⟫_ℝ := by
              intro z; rw [InnerProductSpace.toDual_symm_apply]; simp
            have hS : ∀ z (r : ℝ), ψ z < r → u < ⟪v, z⟫_ℝ + r * s := by
              intro z r hr
              have := hfK (z, r) (subset_closure hr)
              rwa [hfe, hv] at this
            have hy : ⟪v, y⟫_ℝ + t * s < u := by rw [hfe, hv] at hfu; exact hfu
            by_cases hdom : ∃ z1, ψ z1 < ⊤
            · obtain ⟨z1, hz1⟩ := hdom
              obtain ⟨r0, hr0, -⟩ := EReal.lt_iff_exists_real_btwn.mp hz1
              have hs0 : 0 ≤ s := by
                by_contra hneg
                push_neg at hneg
                set R := (⟪v, z1⟫_ℝ - u) / (-s)
                have hR : R * (-s) = ⟪v, z1⟫_ℝ - u := by
                  simp only [R]; rw [div_mul_cancel₀ _ (by linarith : (-s) ≠ 0)]
                have h1 := hS z1 (max r0 R) (lt_of_lt_of_le hr0 (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
                have h2 : R * (-s) ≤ max r0 R * (-s) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
                nlinarith
              rcases hs0.eq_or_lt with hs0 | hs0
              · -- vertical case
                have hdomv : ∀ z, ψ z < ⊤ → u < ⟪v, z⟫_ℝ := by
                  intro z hz
                  obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.mp hz
                  have := hS z r hr
                  rw [← hs0] at this; simpa using this
                rw [← hs0] at hy
                simp only [mul_zero, add_zero] at hy
                set d := u - ⟪v, y⟫_ℝ
                have hd : 0 < d := by simp only [d]; linarith
                set lam := (|t - (⟪y, x0⟫_ℝ - c0)| + 1) / d
                have hlam : 0 ≤ lam := by positivity
                have hlamd : lam * d = |t - (⟪y, x0⟫_ℝ - c0)| + 1 := by simp only [lam]; field_simp
                refine ⟨x0 - lam • v, c0 - lam * u, fun z => ?_, ?_⟩
                · rcases eq_top_or_lt_top (ψ z) with htop | hlt
                  · rw [htop]; exact le_top
                  · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hx0 z)
                    have := hdomv z hlt
                    rw [inner_sub_right, inner_smul_right, real_inner_comm v z]
                    nlinarith [mul_le_mul_of_nonneg_left this.le hlam]
                · rw [inner_sub_right, inner_smul_right, real_inner_comm v y]
                  have : t - (⟪y, x0⟫_ℝ - c0) ≤ |t - (⟪y, x0⟫_ℝ - c0)| := le_abs_self _
                  simp only [d] at hlamd
                  nlinarith
              · refine ⟨-(s⁻¹) • v, -(u / s), fun z => ?_, ?_⟩
                · have he : ⟪z, -(s⁻¹) • v⟫_ℝ - -(u / s) = (u - ⟪v, z⟫_ℝ) / s := by
                    rw [inner_smul_right, real_inner_comm v z]; field_simp; ring
                  rw [he]
                  by_contra hlt
                  push_neg at hlt
                  have := hS z _ hlt
                  have : (u - ⟪v, z⟫_ℝ) / s * s = u - ⟪v, z⟫_ℝ := by field_simp
                  linarith
                · have he : ⟪y, -(s⁻¹) • v⟫_ℝ - -(u / s) = (u - ⟪v, y⟫_ℝ) / s := by
                    rw [inner_smul_right, real_inner_comm v y]; field_simp; ring
                  rw [he, lt_div_iff₀ hs0]
                  linarith
            · push_neg at hdom
              refine ⟨0, -(t + 1), fun z => ?_, ?_⟩
              · rw [top_le_iff.mp (hdom z)]; exact le_top
              · simp
          have lemH2 : ∀ ψ : E → EReal, (∀ x, ψ x ≠ ⊥) → EConvex ψ → ConvexOn ℝ (effDom ψ) (fun x => (ψ x).toReal) := by
            intro ψ hbot hconv
            have key : ∀ x1 ∈ effDom ψ, ∀ x2 ∈ effDom ψ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
                ψ (a • x1 + b • x2) ≤ (((a * (ψ x1).toReal + b * (ψ x2).toReal) : ℝ) : EReal) := by
              intro x1 h1 x2 h2 a b ha hb hab
              have p1 : (x1, (ψ x1).toReal) ∈ {p : E × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} :=
                EReal.le_coe_toReal h1
              have p2 : (x2, (ψ x2).toReal) ∈ {p : E × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} :=
                EReal.le_coe_toReal h2
              have := hconv p1 p2 ha hb hab
              simpa using this
            refine ⟨?_, ?_⟩
            · intro x1 h1 x2 h2 a b ha hb hab
              have := key x1 h1 x2 h2 a b ha hb hab
              exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this
            · intro x1 h1 x2 h2 a b ha hb hab
              have := key x1 h1 x2 h2 a b ha hb hab
              simp only [smul_eq_mul]
              have h := EReal.toReal_le_toReal this (hbot _) (EReal.coe_ne_top _)
              rw [EReal.toReal_coe] at h
              exact h
          have lemRi : ∀ (D : Set E) (x0 : E), x0 ∈ intrinsicInterior ℝ D → ∃ ε > 0, ∀ p ∈ affineSpan ℝ D, dist p x0 < ε → p ∈ D := by
            intro D x0 hx0
            rw [mem_intrinsicInterior] at hx0
            obtain ⟨y, hy, rfl⟩ := hx0
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
            obtain ⟨ε, hε, hball⟩ := hy
            refine ⟨ε, hε, fun p hp hd => ?_⟩
            have : (⟨p, hp⟩ : affineSpan ℝ D) ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, Subtype.dist_eq]; exact hd
            exact hball this
          have lemH3 : ∀ (ψ : E → EReal) (a1 a2 : E) (p1 p2 l m : ℝ), conj ψ a1 ≤ p1 → conj ψ a2 ≤ p2 → 0 ≤ l → 0 ≤ m → l + m = 1 → conj ψ (l • a1 + m • a2) ≤ ((l * p1 + m * p2 : ℝ) : EReal) := by
            intro ψ a1 a2 p1 p2 l m h1 h2 hl hm hlm
            unfold conj at h1 h2 ⊢
            apply iSup_le
            intro x
            have g1 := le_trans (le_iSup (fun x => ((⟪x, a1⟫_ℝ : ℝ) : EReal) - ψ x) x) h1
            have g2 := le_trans (le_iSup (fun x => ((⟪x, a2⟫_ℝ : ℝ) : EReal) - ψ x) x) h2
            generalize ψ x = q at g1 g2 ⊢
            induction q using EReal.rec with
            | bot => simp at g1
            | top => simp
            | coe F =>
              rw [← EReal.coe_sub] at g1 g2 ⊢
              rw [EReal.coe_le_coe_iff] at g1 g2 ⊢
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              have hF : F = l * F + m * F := by rw [← add_mul, hlm, one_mul]
              nlinarith [mul_le_mul_of_nonneg_left g1 hl, mul_le_mul_of_nonneg_left g2 hm]
          have lemB : ∀ ψ : E → EReal, IsProperConvex ψ → ∃ v : E, ∃ c : ℝ, ∀ z, ((⟪z, v⟫_ℝ - c : ℝ) : EReal) ≤ ψ z := by
            intro ψ ⟨hbot, ⟨x1, hx1⟩, hconv⟩
            have hcv := lemH2 ψ hbot hconv
            obtain ⟨x0, hx0⟩ := Set.Nonempty.intrinsicInterior hcv.1 ⟨x1, hx1⟩
            obtain ⟨ε, hε, hball⟩ := lemRi _ x0 hx0
            have hx0D : x0 ∈ effDom ψ := intrinsicInterior_subset hx0
            have hcv' := hcv.translate_right x0
            obtain ⟨w, hw⟩ := lemA (affineSpan ℝ (effDom ψ)).direction ((fun z => x0 + z) ⁻¹' effDom ψ)
              ((fun x => (ψ x).toReal) ∘ fun z => x0 + z) (by
                intro z hz
                have : z = (x0 + z) -ᵥ x0 := by simp
                rw [this]
                exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hz)
                  (subset_affineSpan ℝ _ hx0D)) (by
                refine ⟨ε, hε, fun z hz hzn => ?_⟩
                show x0 + z ∈ effDom ψ
                apply hball
                · have := AffineSubspace.vadd_mem_of_mem_direction hz (subset_affineSpan ℝ _ hx0D)
                  rwa [vadd_eq_add, add_comm] at this
                · simpa [dist_eq_norm] using hzn) hcv'
            refine ⟨w, ⟪x0, w⟫_ℝ - (ψ x0).toReal, fun z => ?_⟩
            by_cases hz : ψ z = ⊤
            · rw [hz]; exact le_top
            · have := hw (z - x0) (by show ψ (x0 + (z - x0)) ≠ ⊤; simpa using hz)
              simp only [Function.comp, add_zero, add_sub_cancel] at this
              rw [← EReal.coe_toReal hz (hbot z), EReal.coe_le_coe_iff]
              rw [inner_sub_left] at this
              linarith
          have part1 : ((effDom (lscHull f) ∩ effDom (lscHull g)).Nonempty → conj (fun x => lscHull f x + lscHull g x) = lscHull (infConv (conj f) (conj g))) := by
            -- EReal helpers
            have hE1 : ∀ (r : ℝ) (A B : EReal), A ≠ ⊥ → B ≠ ⊥ →
                ((r : EReal) - A ≤ B → (r : EReal) - B ≤ A) := by
              intro r A B hA hB h
              induction A using EReal.rec with
              | bot => exact absurd rfl hA
              | top => exact le_top
              | coe A =>
                induction B using EReal.rec with
                | bot => exact absurd rfl hB
                | top => simp
                | coe B =>
                  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h ⊢; linarith
            have hE2 : ∀ (α β : ℝ) (P Q : EReal), P ≠ ⊥ → Q ≠ ⊥ →
                ((α + β : ℝ) : EReal) - (P + Q) = ((α : EReal) - P) + ((β : EReal) - Q) := by
              intro α β P Q hP hQ
              induction P using EReal.rec with
              | bot => exact absurd rfl hP
              | top =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp
                | coe Q => simp
              | coe P =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp
                | coe Q =>
                  rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
                  congr 1; ring
            have hE3 : ∀ (c : ℝ) (A B : EReal), A ≠ ⊥ → B ≠ ⊥ → (c : EReal) < A + B →
                ∃ t1 t2 : ℝ, (t1 : EReal) < A ∧ (t2 : EReal) < B ∧ c < t1 + t2 := by
              intro c A B hA hB h
              induction A using EReal.rec with
              | bot => exact absurd rfl hA
              | top =>
                induction B using EReal.rec with
                | bot => exact absurd rfl hB
                | top => exact ⟨c + 1, 0, EReal.coe_lt_top _, EReal.coe_lt_top _, by linarith⟩
                | coe B => exact ⟨c - B + 2, B - 1, EReal.coe_lt_top _,
                    EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
              | coe A =>
                induction B using EReal.rec with
                | bot => exact absurd rfl hB
                | top => exact ⟨A - 1, c - A + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
                    EReal.coe_lt_top _, by linarith⟩
                | coe B =>
                  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
                  refine ⟨A - (A + B - c) / 3, B - (A + B - c) / 3, EReal.coe_lt_coe_iff.mpr (by linarith),
                    EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
            have hE4 : ∀ (r c : ℝ) (A : EReal), ((r - c : ℝ) : EReal) ≤ A → (r : EReal) - A ≤ c := by
              intro r c A h
              induction A using EReal.rec with
              | bot => exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
              | top => simp
              | coe A =>
                rw [EReal.coe_le_coe_iff] at h; rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
            have hE5 : ∀ (P Q : EReal) (r : ℝ), P ≠ ⊥ → Q ≠ ⊥ → P + Q < r →
                ∃ p q : ℝ, P = p ∧ Q = q ∧ p + q < r := by
              intro P Q r hP hQ h
              induction P using EReal.rec with
              | bot => exact absurd rfl hP
              | top =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp at h
                | coe Q => simp at h
              | coe P =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp at h
                | coe Q =>
                  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
                  exact ⟨P, Q, rfl, rfl, h⟩
            have hstrict : ∀ (l m x1 y1 x2 y2 : ℝ), 0 ≤ l → 0 ≤ m → l + m = 1 → x1 < y1 → x2 < y2 →
                l * x1 + m * x2 < l * y1 + m * y2 := by
              intro l m x1 y1 x2 y2 hl hm hlm h1 h2
              rcases hl.eq_or_lt with hl0 | hl0
              · subst hl0; simp at hlm; subst hlm; linarith
              · nlinarith [mul_lt_mul_of_pos_left h1 hl0, mul_le_mul_of_nonneg_left h2.le hm]
            have hSE : ∀ ψ : E → EReal, EConvex ψ → Convex ℝ {p : E × ℝ | ψ p.1 < p.2} := by
              intro ψ hψ p hp q hq a b ha hb hab
              obtain ⟨r1, hr1, hr1'⟩ := EReal.lt_iff_exists_real_btwn.mp hp
              obtain ⟨r2, hr2, hr2'⟩ := EReal.lt_iff_exists_real_btwn.mp hq
              have m1 : (p.1, r1) ∈ {p : E × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} := hr1.le
              have m2 : (q.1, r2) ∈ {p : E × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} := hr2.le
              have := hψ m1 m2 ha hb hab
              simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] at this ⊢
              refine lt_of_le_of_lt this (EReal.coe_lt_coe_iff.mpr ?_)
              exact hstrict a b r1 p.2 r2 q.2 ha hb hab (EReal.coe_lt_coe_iff.mp hr1')
                (EReal.coe_lt_coe_iff.mp hr2')
            -- conj bounds
            have hconj_low : ∀ ψ : E → EReal, ∀ a z, ((⟪z, a⟫_ℝ : ℝ) : EReal) - ψ z ≤ conj ψ a :=
              fun ψ a z => le_iSup (fun x => ((⟪x, a⟫_ℝ : ℝ) : EReal) - ψ x) z
            have hconj_bot : ∀ ψ : E → EReal, IsProperConvex ψ → ∀ a, conj ψ a ≠ ⊥ := by
              intro ψ hψ a
              obtain ⟨x1, hx1⟩ := hψ.2.1
              have := hconj_low ψ a x1
              intro hbot
              rw [hbot, le_bot_iff, ← EReal.coe_toReal hx1 (hψ.1 x1), ← EReal.coe_sub] at this
              exact EReal.coe_ne_bot _ this
            have hconj_le : ∀ ψ : E → EReal, ∀ a (c : ℝ), (∀ z, ((⟪z, a⟫_ℝ - c : ℝ) : EReal) ≤ ψ z) →
                conj ψ a ≤ c := fun ψ a c h => iSup_le fun z => hE4 _ _ _ (h z)
            have hcl_bot : ∀ ψ : E → EReal, IsProperConvex ψ → ∀ x, lscHull ψ x ≠ ⊥ := by
              intro ψ hψ x
              obtain ⟨v, c, hvc⟩ := lemB ψ hψ
              have := lemH1 ψ v (c : EReal) (fun z => by rw [← EReal.coe_sub]; exact hvc z) x
              intro hb; rw [hb, le_bot_iff, ← EReal.coe_sub] at this; exact EReal.coe_ne_bot _ this
            have hcl_low : ∀ ψ : E → EReal, IsProperConvex ψ → ∀ a x,
                ((⟪x, a⟫_ℝ : ℝ) : EReal) - lscHull ψ x ≤ conj ψ a := by
              intro ψ hψ a x
              have := lemH1 ψ a (conj ψ a) (fun z => hE1 _ _ _ (hψ.1 z) (hconj_bot ψ hψ a)
                (hconj_low ψ a z)) x
              exact hE1 _ _ _ (hconj_bot ψ hψ a) (hcl_bot ψ hψ x) this
            intro hne
            obtain ⟨x0, hx0f, hx0g⟩ := hne
            set h : E → EReal := fun x => lscHull f x + lscHull g x with hh
            set φ := infConv (conj f) (conj g) with hφdef
            have hφlow : ∀ x z, ((⟪z, x⟫_ℝ : ℝ) : EReal) - h x ≤ φ z := by
              intro x z
              apply le_iInf
              intro a
              have e : ⟪z, x⟫_ℝ = ⟪x, a⟫_ℝ + ⟪x, z - a⟫_ℝ := by
                rw [← inner_add_right, add_sub_cancel, real_inner_comm]
              rw [e, hE2 _ _ _ _ (hcl_bot f hf x) (hcl_bot g hg x)]
              exact add_le_add (hcl_low f hf a x) (hcl_low g hg (z - a) x)
            have hφbot : ∀ z, φ z ≠ ⊥ := by
              intro z hz
              have := hφlow x0 z
              rw [hz, le_bot_iff] at this
              have hx0 : h x0 = ((lscHull f x0).toReal + (lscHull g x0).toReal : ℝ) := by
                simp only [hh]
                rw [EReal.coe_add, EReal.coe_toReal hx0f (hcl_bot f hf x0),
                  EReal.coe_toReal hx0g (hcl_bot g hg x0)]
              rw [hx0, ← EReal.coe_sub] at this
              exact EReal.coe_ne_bot _ this
            have hφmin : ∃ x0 : E, ∃ c0 : ℝ, ∀ z, ((⟪z, x0⟫_ℝ - c0 : ℝ) : EReal) ≤ φ z := by
              refine ⟨x0, (lscHull f x0).toReal + (lscHull g x0).toReal, fun z => ?_⟩
              have := hφlow x0 z
              have hx0 : h x0 = ((lscHull f x0).toReal + (lscHull g x0).toReal : ℝ) := by
                simp only [hh]
                rw [EReal.coe_add, EReal.coe_toReal hx0f (hcl_bot f hf x0),
                  EReal.coe_toReal hx0g (hcl_bot g hg x0)]
              rwa [hx0, ← EReal.coe_sub] at this
            have hφconv : Convex ℝ {p : E × ℝ | φ p.1 < p.2} := by
              intro p hp q hq l m hl hm hlm
              have hp' : (⨅ y, conj f y + conj g (p.1 - y)) < (p.2 : EReal) := hp
              have hq' : (⨅ y, conj f y + conj g (q.1 - y)) < (q.2 : EReal) := hq
              obtain ⟨a1, ha1⟩ := iInf_lt_iff.mp hp'
              obtain ⟨a2, ha2⟩ := iInf_lt_iff.mp hq'
              obtain ⟨p1, q1, hp1, hq1, hpq1⟩ := hE5 _ _ _ (hconj_bot f hf a1) (hconj_bot g hg _) ha1
              obtain ⟨p2, q2, hp2, hq2, hpq2⟩ := hE5 _ _ _ (hconj_bot f hf a2) (hconj_bot g hg _) ha2
              have k1 := lemH3 f a1 a2 p1 p2 l m hp1.le hp2.le hl hm hlm
              have k2 := lemH3 g (p.1 - a1) (q.1 - a2) q1 q2 l m hq1.le hq2.le hl hm hlm
              show φ (l • p + m • q).1 < ((l • p + m • q).2 : EReal)
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              have e : l • p.1 + m • q.1 - (l • a1 + m • a2) = l • (p.1 - a1) + m • (q.1 - a2) := by
                simp only [smul_sub]; abel
              calc φ (l • p.1 + m • q.1) ≤ conj f (l • a1 + m • a2) + conj g (l • p.1 + m • q.1 - (l • a1 + m • a2)) :=
                    iInf_le _ _
                _ ≤ ((l * p1 + m * p2 : ℝ) : EReal) + ((l * q1 + m * q2 : ℝ) : EReal) := by
                    rw [e]; exact add_le_add k1 k2
                _ < ((l * p.2 + m * q.2 : ℝ) : EReal) := by
                    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
                    have := hstrict l m (p1 + q1) p.2 (p2 + q2) q.2 hl hm hlm hpq1 hpq2
                    linarith
            funext y
            apply le_antisymm
            · apply iSup_le
              intro x
              have := lemH1 φ x (h x) (hφlow x) y
              rwa [real_inner_comm] at this
            · by_contra hlt
              push_neg at hlt
              obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
              obtain ⟨x, c, hmin, hty⟩ := lemS φ hφconv hφmin y t ht2
              have hxc : h x ≤ c := by
                by_contra hcx
                push_neg at hcx
                obtain ⟨t1, t2, h1, h2, h12⟩ := hE3 c _ _ (hcl_bot f hf x) (hcl_bot g hg x) hcx
                obtain ⟨a, c1, hmin1, ht1'⟩ := lemS f (hSE f hf.2.2) (lemB f hf) x t1 h1
                obtain ⟨b, c2, hmin2, ht2'⟩ := lemS g (hSE g hg.2.2) (lemB g hg) x t2 h2
                have k1 := hconj_le f a c1 hmin1
                have k2 := hconj_le g b c2 hmin2
                have k3 : φ (a + b) ≤ conj f a + conj g (a + b - a) := iInf_le _ _
                rw [add_sub_cancel_left] at k3
                have k4 := (hmin (a + b)).trans (k3.trans (add_le_add k1 k2))
                rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left] at k4
                rw [real_inner_comm x a, real_inner_comm x b] at k4
                linarith
              have k := hconj_low h y x
              have k' : ((⟪x, y⟫_ℝ - c : ℝ) : EReal) ≤ ((⟪x, y⟫_ℝ : ℝ) : EReal) - h x := by
                rw [EReal.coe_sub]
                exact EReal.sub_le_sub le_rfl hxc
              have := (k'.trans k).trans ht1.le
              rw [EReal.coe_le_coe_iff, real_inner_comm] at this
              linarith
          have part2 : ((intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (effDom g)).Nonempty → ∀ y : E, conj (fun x => f x + g x) y = infConv (conj f) (conj g) y ∧ ∃ u : E, infConv (conj f) (conj g) y = conj f u + conj g (y - u)) := by
            have hE2 : ∀ (α β : ℝ) (P Q : EReal), P ≠ ⊥ → Q ≠ ⊥ →
                ((α + β : ℝ) : EReal) - (P + Q) = ((α : EReal) - P) + ((β : EReal) - Q) := by
              intro α β P Q hP hQ
              induction P using EReal.rec with
              | bot => exact absurd rfl hP
              | top =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp
                | coe Q => simp
              | coe P =>
                induction Q using EReal.rec with
                | bot => exact absurd rfl hQ
                | top => simp
                | coe Q =>
                  rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
                  congr 1; ring
            have hE4 : ∀ (r c : ℝ) (A : EReal), ((r - c : ℝ) : EReal) ≤ A → (r : EReal) - A ≤ c := by
              intro r c A h
              induction A using EReal.rec with
              | bot => exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
              | top => simp
              | coe A =>
                rw [EReal.coe_le_coe_iff] at h; rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
            have hstrict : ∀ (l m x1 y1 x2 y2 : ℝ), 0 ≤ l → 0 ≤ m → l + m = 1 → x1 < y1 → x2 < y2 →
                l * x1 + m * x2 < l * y1 + m * y2 := by
              intro l m x1 y1 x2 y2 hl hm hlm h1 h2
              rcases hl.eq_or_lt with hl0 | hl0
              · subst hl0; simp at hlm; subst hlm; linarith
              · nlinarith [mul_lt_mul_of_pos_left h1 hl0, mul_le_mul_of_nonneg_left h2.le hm]
            have hconj_low : ∀ ψ : E → EReal, ∀ a z, ((⟪z, a⟫_ℝ : ℝ) : EReal) - ψ z ≤ conj ψ a :=
              fun ψ a z => le_iSup (fun x => ((⟪x, a⟫_ℝ : ℝ) : EReal) - ψ x) z
            have hconj_bot : ∀ ψ : E → EReal, IsProperConvex ψ → ∀ a, conj ψ a ≠ ⊥ := by
              intro ψ hψ a
              obtain ⟨x1, hx1⟩ := hψ.2.1
              have := hconj_low ψ a x1
              intro hbot
              rw [hbot, le_bot_iff, ← EReal.coe_toReal hx1 (hψ.1 x1), ← EReal.coe_sub] at this
              exact EReal.coe_ne_bot _ this
            have hconj_le : ∀ ψ : E → EReal, ∀ a (c : ℝ), (∀ z, ((⟪z, a⟫_ℝ - c : ℝ) : EReal) ≤ ψ z) →
                conj ψ a ≤ c := fun ψ a c h => iSup_le fun z => hE4 _ _ _ (h z)
            have hconj_le' : ∀ (ψ : E → EReal) a (c : ℝ), (∀ z, ψ z ≠ ⊥) →
                (∀ z, ψ z ≠ ⊤ → ⟪z, a⟫_ℝ - (ψ z).toReal ≤ c) → conj ψ a ≤ c := by
              intro ψ a c hbot h
              apply hconj_le; intro z
              by_cases hz : ψ z = ⊤
              · rw [hz]; exact le_top
              · rw [← EReal.coe_toReal hz (hbot z), EReal.coe_le_coe_iff]; linarith [h z hz]
            intro hne y
            obtain ⟨x0, hx0f, hx0g⟩ := hne
            have hx0f' : f x0 ≠ ⊤ := intrinsicInterior_subset hx0f
            have hx0g' : g x0 ≠ ⊤ := intrinsicInterior_subset hx0g
            have easy : ∀ u, conj (fun x => f x + g x) y ≤ conj f u + conj g (y - u) := by
              intro u
              apply iSup_le; intro x
              have e : ⟪x, y⟫_ℝ = ⟪x, u⟫_ℝ + ⟪x, y - u⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
              show ((⟪x, y⟫_ℝ : ℝ) : EReal) - (f x + g x) ≤ _
              rw [e, hE2 _ _ _ _ (hf.1 x) (hg.1 x)]
              exact add_le_add (hconj_low f u x) (hconj_low g (y - u) x)
            have hard : ∃ u, conj f u + conj g (y - u) ≤ conj (fun x => f x + g x) y := by
              set S := conj (fun x => f x + g x) y with hSdef
              by_cases hStop : S = ⊤
              · exact ⟨0, hStop ▸ le_top⟩
              have hSbot : S ≠ ⊥ := by
                intro hb
                have := hconj_low (fun x => f x + g x) y x0
                rw [← hSdef, hb, le_bot_iff] at this
                rw [← EReal.coe_toReal hx0f' (hf.1 x0), ← EReal.coe_toReal hx0g' (hg.1 x0),
                  ← EReal.coe_add, ← EReal.coe_sub] at this
                exact EReal.coe_ne_bot _ this
              set M := S.toReal with hMdef
              have hSM : S = (M : EReal) := (EReal.coe_toReal hStop hSbot).symm
              have hM : ∀ x, f x ≠ ⊤ → g x ≠ ⊤ → ⟪x, y⟫_ℝ - (f x).toReal - (g x).toReal ≤ M := by
                intro x hfx hgx
                have := hconj_low (fun x => f x + g x) y x
                rw [← hSdef, hSM] at this
                rw [← EReal.coe_toReal hfx (hf.1 x), ← EReal.coe_toReal hgx (hg.1 x), ← EReal.coe_add,
                  ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
                linarith
              have hfc := lemH2 f hf.1 hf.2.2
              have hgc := lemH2 g hg.1 hg.2.2
              obtain ⟨ε1, hε1, hb1⟩ := lemRi _ x0 hx0f
              obtain ⟨ε2, hε2, hb2⟩ := lemRi _ x0 hx0g
              set L1 := (affineSpan ℝ (effDom f)).direction with hL1
              set L2 := (affineSpan ℝ (effDom g)).direction with hL2
              have hx0A1 : x0 ∈ affineSpan ℝ (effDom f) :=
                subset_affineSpan ℝ _ (intrinsicInterior_subset hx0f)
              have hx0A2 : x0 ∈ affineSpan ℝ (effDom g) :=
                subset_affineSpan ℝ _ (intrinsicInterior_subset hx0g)
              have hin1 : ∀ a ∈ L1, ‖a‖ < ε1 → x0 + a ∈ effDom f := by
                intro a ha hna
                apply hb1
                · have := AffineSubspace.vadd_mem_of_mem_direction ha hx0A1
                  rwa [vadd_eq_add, add_comm] at this
                · simpa [dist_eq_norm] using hna
              have hin2 : ∀ a ∈ L2, ‖a‖ < ε2 → x0 + a ∈ effDom g := by
                intro a ha hna
                apply hb2
                · have := AffineSubspace.vadd_mem_of_mem_direction ha hx0A2
                  rwa [vadd_eq_add, add_comm] at this
                · simpa [dist_eq_norm] using hna
              set T : (L1 × L2) →ₗ[ℝ] E := L1.subtype.coprod L2.subtype with hT
              set L := LinearMap.range T with hL
              set C : Set E := {z | ∃ v ∈ effDom f, ∃ x ∈ effDom g, z = v - x} with hC
              have hCL : C ⊆ L := by
                rintro z ⟨v, hv, x, hx, rfl⟩
                refine ⟨(⟨v - x0, ?_⟩, ⟨-(x - x0), ?_⟩), ?_⟩
                · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hv) hx0A1
                · exact L2.neg_mem (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) hx0A2)
                · simp [T]
              have hball : ∃ δ > 0, ∀ z ∈ L, ‖z‖ < δ → z ∈ C := by
                set T' := T.rangeRestrict with hT'
                have hopen : IsOpenMap T' := T'.isOpenMap_of_finiteDimensional T.surjective_rangeRestrict
                set U : Set (L1 × L2) := {q | ‖(q.1 : E)‖ < ε1} ∩ {q | ‖(q.2 : E)‖ < ε2} with hU
                have hUo : IsOpen U :=
                  (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
                    continuous_const).inter
                  (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
                    continuous_const)
                have h0 : (0 : L) ∈ T' '' U := ⟨0, ⟨by simpa using hε1, by simpa using hε2⟩, map_zero _⟩
                obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp ((hopen U hUo).mem_nhds h0)
                refine ⟨δ, hδ, fun z hz hzn => ?_⟩
                have : (⟨z, hz⟩ : L) ∈ Metric.ball 0 δ := by
                  rw [Metric.mem_ball, dist_zero_right]; exact hzn
                obtain ⟨q, ⟨hq1, hq2⟩, hqz⟩ := hδb this
                have hz' : z = (q.1 : E) + (q.2 : E) := by
                  have := congrArg Subtype.val hqz
                  simp [T', T] at this
                  exact this.symm
                refine ⟨x0 + q.1, hin1 _ q.1.2 hq1, x0 + -(q.2 : E), hin2 _ (L2.neg_mem q.2.2)
                  (by simpa using hq2), ?_⟩
                rw [hz']; abel
              obtain ⟨δ, hδ, hδb⟩ := hball
              set val : E → E → ℝ := fun v x => (f v).toReal - ⟪v, y⟫_ℝ + (g x).toReal with hval_def
              have hval : ∀ v1 ∈ effDom f, ∀ x1 ∈ effDom g, ∀ v2 ∈ effDom f, ∀ x2 ∈ effDom g,
                  ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
                  l • v1 + m • v2 ∈ effDom f ∧ l • x1 + m • x2 ∈ effDom g ∧
                  val (l • v1 + m • v2) (l • x1 + m • x2) ≤ l * val v1 x1 + m * val v2 x2 := by
                intro v1 hv1 x1 hx1 v2 hv2 x2 hx2 l m hl hm hlm
                refine ⟨hfc.1 hv1 hv2 hl hm hlm, hgc.1 hx1 hx2 hl hm hlm, ?_⟩
                have k1 := hfc.2 hv1 hv2 hl hm hlm
                have k2 := hgc.2 hx1 hx2 hl hm hlm
                simp only [smul_eq_mul] at k1 k2
                simp only [val, inner_add_left, real_inner_smul_left]
                linarith
              set Rset : E → Set ℝ := fun z =>
                {r | ∃ v ∈ effDom f, ∃ x ∈ effDom g, z = v - x ∧ r = val v x} with hRset
              set p : E → ℝ := fun z => sInf (Rset z) with hp
              have hRne : ∀ z ∈ C, (Rset z).Nonempty := by
                rintro z ⟨v, hv, x, hx, rfl⟩; exact ⟨_, v, hv, x, hx, rfl, rfl⟩
              have hbdd : ∀ z ∈ C, BddBelow (Rset z) := by
                intro z hz
                set η := δ / (2 * (‖z‖ + 1)) with hη_def
                have hη : 0 < η := by positivity
                have hηz : ‖(-η) • z‖ < δ := by
                  rw [norm_smul, norm_neg, Real.norm_of_nonneg hη.le]
                  simp only [η]
                  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                  nlinarith [norm_nonneg z]
                obtain ⟨v', hv', x', hx', hz'⟩ := hδb _ (L.smul_mem _ (hCL hz)) hηz
                refine ⟨(-M - (1 / (1 + η)) * val v' x') / (η / (1 + η)), ?_⟩
                rintro r ⟨v, hv, x, hx, rfl, rfl⟩
                obtain ⟨kv, kx, kval⟩ := hval v hv x hx v' hv' x' hx' (η / (1 + η)) (1 / (1 + η))
                  (by positivity) (by positivity) (by field_simp; ring)
                have hv'eq : v' = x' + (-η) • (v - x) := by rw [hz']; abel
                have heq : (η / (1 + η)) • x + (1 / (1 + η)) • x' =
                    (η / (1 + η)) • v + (1 / (1 + η)) • v' := by
                  rw [hv'eq, smul_add, smul_smul, smul_sub]
                  have hc : 1 / (1 + η) * -η = -(η / (1 + η)) := by ring
                  rw [hc, neg_smul, neg_smul]; abel
                rw [heq] at kx kval
                have := hM _ kv kx
                simp only [val] at kval ⊢
                rw [div_le_iff₀ (by positivity)]
                linarith
              have hCconv : Convex ℝ C := by
                rintro _ ⟨v1, hv1, x1, hx1, rfl⟩ _ ⟨v2, hv2, x2, hx2, rfl⟩ l m hl hm hlm
                obtain ⟨kv, kx, -⟩ := hval v1 hv1 x1 hx1 v2 hv2 x2 hx2 l m hl hm hlm
                exact ⟨_, kv, _, kx, by simp only [smul_sub]; abel⟩
              have hpconv : ConvexOn ℝ C p := by
                refine ⟨hCconv, ?_⟩
                intro z1 hz1 z2 hz2 l m hl hm hlm
                apply le_of_forall_pos_lt_add
                intro ε hε
                obtain ⟨r1, ⟨v1, hv1, x1, hx1, hz1e, rfl⟩, hr1⟩ :=
                  exists_lt_of_csInf_lt (hRne z1 hz1) (lt_add_of_pos_right (p z1) hε)
                obtain ⟨r2, ⟨v2, hv2, x2, hx2, hz2e, rfl⟩, hr2⟩ :=
                  exists_lt_of_csInf_lt (hRne z2 hz2) (lt_add_of_pos_right (p z2) hε)
                obtain ⟨kv, kx, kval⟩ := hval v1 hv1 x1 hx1 v2 hv2 x2 hx2 l m hl hm hlm
                have hle : p (l • z1 + m • z2) ≤ val (l • v1 + m • v2) (l • x1 + m • x2) :=
                  csInf_le (hbdd _ (hCconv hz1 hz2 hl hm hlm))
                    ⟨_, kv, _, kx, by rw [hz1e, hz2e]; simp only [smul_sub]; abel, rfl⟩
                have hs := hstrict l m _ _ _ _ hl hm hlm hr1 hr2
                have hlε : l * ε + m * ε = ε := by rw [← add_mul, hlm, one_mul]
                simp only [smul_eq_mul]
                nlinarith
              obtain ⟨w, hw⟩ := lemA L C p hCL ⟨δ, hδ, hδb⟩ hpconv
              have hp0 : -M ≤ p 0 := by
                apply le_csInf (hRne 0 ⟨x0, hx0f', x0, hx0g', (sub_self _).symm⟩)
                rintro r ⟨v, hv, x, hx, h0, rfl⟩
                have hvx : x = v := by rw [eq_comm, ← sub_eq_zero]; exact h0.symm
                subst hvx
                have := hM x hv hx; simp only [val]; linarith
              have hkey : ∀ v ∈ effDom f, ∀ x ∈ effDom g, -M + ⟪v - x, w⟫_ℝ ≤ val v x := by
                intro v hv x hx
                have h1 : p (v - x) ≤ val v x :=
                  csInf_le (hbdd _ ⟨v, hv, x, hx, rfl⟩) ⟨v, hv, x, hx, rfl, rfl⟩
                have h2 := hw (v - x) ⟨v, hv, x, hx, rfl⟩
                linarith
              have B : ∀ x ∈ effDom g, ∀ v ∈ effDom f,
                  (⟪v, y + w⟫_ℝ - (f v).toReal) + (⟪x, -w⟫_ℝ - (g x).toReal) ≤ M := by
                intro x hx v hv
                have := hkey v hv x hx
                rw [inner_sub_left] at this
                rw [inner_add_right, inner_neg_right]
                simp only [val] at this
                linarith
              refine ⟨y + w, ?_⟩
              have hyu : y - (y + w) = -w := by abel
              rw [hyu, hSM]
              have k1 : conj f (y + w) ≤ ((M - (⟪x0, -w⟫_ℝ - (g x0).toReal) : ℝ) : EReal) :=
                hconj_le' f _ _ hf.1 (fun v hv => by have := B x0 hx0g' v hv; linarith)
              have hfr : conj f (y + w) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) k1
              set Fs := (conj f (y + w)).toReal with hFsdef
              have hFs : conj f (y + w) = Fs := (EReal.coe_toReal hfr (hconj_bot f hf _)).symm
              have k2 : conj g (-w) ≤ ((M - Fs : ℝ) : EReal) := by
                apply hconj_le' g _ _ hg.1
                intro x hx
                have : Fs ≤ M - (⟪x, -w⟫_ℝ - (g x).toReal) := by
                  have := hconj_le' f _ (M - (⟪x, -w⟫_ℝ - (g x).toReal)) hf.1
                    (fun v hv => by have := B x hx v hv; linarith)
                  rw [hFs, EReal.coe_le_coe_iff] at this; exact this
                linarith
              rw [hFs]
              calc (Fs : EReal) + conj g (-w) ≤ (Fs : EReal) + ((M - Fs : ℝ) : EReal) :=
                    add_le_add le_rfl k2
                _ = M := by rw [← EReal.coe_add]; congr 1; ring
            obtain ⟨u, hu⟩ := hard
            have h1 : infConv (conj f) (conj g) y ≤ conj f u + conj g (y - u) := iInf_le _ u
            have h2 : conj (fun x => f x + g x) y ≤ infConv (conj f) (conj g) y := le_iInf easy
            exact ⟨le_antisymm h2 (h1.trans hu), u, le_antisymm h1 (hu.trans h2)⟩
          exact ⟨part1, part2⟩
