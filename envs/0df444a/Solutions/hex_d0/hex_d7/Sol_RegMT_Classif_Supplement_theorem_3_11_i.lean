-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_11_i
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:20.07937+00:00
-- url     : https://prove2.me/submissions/35a4d435-9b29-491f-849c-0081f28e6f5e

import Mathlib
import Definitions.hex_a0.hex_5f.Def_RegMT_Classif_Supplement_Linear

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N J : ℕ}
    (hN : 0 < N) (hJ : 0 < J) (X : Set V) (hclosed : IsClosed X) (hconvex : Convex ℝ X)
    (x : Fin N → V) (hx : ∀ i, x i ∈ X) (y : Fin N → Bool) (a b : Fin J → ℝ)
    (L : ℝ → ℝ) (hL : Piecewise a b L) (hnonneg : ∀ t, 0 ≤ L t)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    (∀ w : V →L[ℝ] ℝ,
      (classRisk X x y κ ρ (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) : EReal) =
        value17 X x y a b κ ρ w) ∧
    (⨅ w : V →L[ℝ] ℝ,
      (classRisk X x y κ ρ (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) : EReal)) =
      ⨅ w : V →L[ℝ] ℝ, value17 X x y a b κ ρ w := by
        classical
        have hLa : ∀ t j, a j * t + b j ≤ L t := by
          intro t j
          have h2 : ((a j * t + b j : ℝ) : EReal) ≤ (L t : EReal) :=
            (hL t) ▸ le_iSup (fun j => ((a j * t + b j : ℝ) : EReal)) j
          exact_mod_cast h2
        have hLex : ∀ t, ∃ j, L t = a j * t + b j := by
          intro t
          haveI : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
          obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ((a j * t + b j : ℝ) : EReal))
          refine ⟨j, ?_⟩
          have := hL t
          rw [← hj] at this
          exact_mod_cast this
        have hsgne : ∀ y y' : Bool, y ≠ y' → DRLogReg.Reformulation.sgn y = - DRLogReg.Reformulation.sgn y' := by
          intro y y' h; cases y <;> cases y' <;> simp_all [DRLogReg.Reformulation.sgn]
        have hd : ∀ ξ ξ' : V × Bool, DRLogReg.Reformulation.featureLabelDist κ ξ ξ' =
            ‖ξ.1 - ξ'.1‖ + (if ξ.2 = ξ'.2 then 0 else κ) := by
          intro ξ ξ'
          rcases ξ with ⟨u, c⟩; rcases ξ' with ⟨u', c'⟩
          cases c <;> cases c' <;> simp [DRLogReg.Reformulation.featureLabelDist, DRLogReg.Reformulation.sgn] <;> norm_num
        have hLc : Continuous L := by
          have hA : ∀ s t, L s ≤ L t + (∑ j, |a j|) * |s - t| := by
            intro s t
            obtain ⟨j, hj⟩ := hLex s
            have h1 := hLa t j
            have h2 : |a j| ≤ ∑ j, |a j| := Finset.single_le_sum (f := fun j => |a j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ j)
            have h3 : a j * (s - t) ≤ |a j| * |s - t| := by rw [← abs_mul]; exact le_abs_self _
            have h4 : |a j| * |s - t| ≤ (∑ j, |a j|) * |s - t| :=
              mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            rw [hj]; nlinarith
          have := LipschitzWith.of_le_add_mul (Real.toNNReal (∑ j, |a j|)) (f := L) (fun s t => by
            rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => abs_nonneg _), Real.dist_eq]
            exact hA s t)
          exact this.continuous
        have hsand : ∀ lam : ℝ, 0 ≤ lam → ∀ (c : V →L[ℝ] ℝ) (z : V) (h : ℝ), z ∈ X →
            (∀ u ∈ X, c u - lam * ‖u - z‖ ≤ h) →
            ∃ p : V →L[ℝ] ℝ, ‖p‖ ≤ lam ∧ ∀ u ∈ X, c u - p (u - z) ≤ h := by
          intro lam hlam c z h hz hch
          set S : Set (V × ℝ) := {p | lam * ‖p.1‖ < p.2} with hS
          set T : Set (V × ℝ) := {p | p.1 + z ∈ X ∧ p.2 ≤ c (p.1 + z) - h} with hT
          have hSo : IsOpen S := isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
          have hSc : Convex ℝ S := by
            intro p hp q hq α β hα hβ hαβ
            simp only [hS, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul] at hp hq ⊢
            have h1 : ‖α • p.1 + β • q.1‖ ≤ α * ‖p.1‖ + β * ‖q.1‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
            have h2 : lam * ‖α • p.1 + β • q.1‖ ≤ lam * (α * ‖p.1‖ + β * ‖q.1‖) :=
              mul_le_mul_of_nonneg_left h1 hlam
            rcases hα.lt_or_eq with hα0 | hα0
            · nlinarith [mul_lt_mul_of_pos_left hp hα0, mul_le_mul_of_nonneg_left hq.le hβ]
            · have hβ1 : β = 1 := by linarith
              subst hβ1; rw [← hα0] at h2 ⊢; simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul] at h2 ⊢
              exact hq
          have hTc : Convex ℝ T := by
            intro p hp q hq α β hα hβ hαβ
            simp only [hT, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul] at hp hq ⊢
            have e : α • p.1 + β • q.1 + z = α • (p.1 + z) + β • (q.1 + z) := by
              calc α • p.1 + β • q.1 + z = α • p.1 + β • q.1 + (α + β) • z := by rw [hαβ, one_smul]
                _ = _ := by rw [add_smul, smul_add, smul_add]; abel
            rw [e]
            refine ⟨hconvex hp.1 hq.1 hα hβ hαβ, ?_⟩
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have hh : α * h + β * h = h := by rw [← add_mul, hαβ, one_mul]
            nlinarith [mul_le_mul_of_nonneg_left hp.2 hα, mul_le_mul_of_nonneg_left hq.2 hβ]
          have hdisj : Disjoint S T := by
            rw [Set.disjoint_left]
            rintro p hp ⟨hp1, hp2⟩
            have := hch _ hp1
            simp only [hS, Set.mem_setOf_eq, add_sub_cancel_right] at hp this
            linarith
          obtain ⟨f, u0, hfS, hfT⟩ := geometric_hahn_banach_open hSc hSo hTc hdisj
          set φ : V →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ V ℝ) with hφ
          set μ : ℝ := f (0, 1) with hμ
          have hf : ∀ v t, f (v, t) = φ v + μ * t := by
            intro v t
            have : ((v, t) : V × ℝ) = (v, 0) + t • ((0 : V), (1 : ℝ)) := by simp
            rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
            simp [hφ, hμ]
          have hS' : ∀ v δ, 0 < δ → φ v + μ * (lam * ‖v‖ + δ) < u0 := by
            intro v δ hδ
            have := hfS (v, lam * ‖v‖ + δ) (by simp [hS]; linarith)
            rwa [hf] at this
          have hT' : ∀ u ∈ X, u0 ≤ φ (u - z) + μ * (c u - h) := by
            intro u hu
            have := hfT (u - z, c u - h) (by simp [hT, hu])
            rwa [hf] at this
          have hμneg : μ < 0 := by
            by_contra hcon
            push_neg at hcon
            have h0 := hT' z hz
            simp only [sub_self, map_zero, zero_add] at h0
            rcases hcon.lt_or_eq with hpos | hzero
            · have h1 := hS' 0 1 one_pos
              have h2 := hch z hz
              simp only [map_zero, norm_zero, mul_zero, zero_add, sub_self, mul_one] at h1 h2
              nlinarith
            · have h1 := hS' 0 1 one_pos
              simp only [map_zero, norm_zero, mul_zero, zero_add, mul_one] at h1
              rw [← hzero] at h0 h1; simp at h0 h1; linarith
          have hμ0 : μ ≠ 0 := hμneg.ne
          have hS'' : ∀ v, φ v + μ * (lam * ‖v‖) ≤ u0 := by
            intro v
            by_contra hcon
            push_neg at hcon
            have := hS' v ((φ v + μ * (lam * ‖v‖) - u0) / (-μ)) (div_pos (by linarith) (by linarith))
            have e : μ * ((φ v + μ * (lam * ‖v‖) - u0) / -μ) = -(φ v + μ * (lam * ‖v‖) - u0) := by
              field_simp
            rw [mul_add, e] at this
            linarith
          have hu0 : 0 ≤ u0 := by simpa using hS'' 0
          have hS3 : ∀ v, φ v + μ * (lam * ‖v‖) ≤ 0 := by
            intro v
            by_contra hcon
            push_neg at hcon
            have := hS'' (((u0 + 1) / (φ v + μ * (lam * ‖v‖))) • v)
            rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul] at this
            have e : (u0 + 1) / (φ v + μ * (lam * ‖v‖)) * φ v +
                μ * (lam * ((u0 + 1) / (φ v + μ * (lam * ‖v‖)) * ‖v‖)) = u0 + 1 := by
              have hD : 0 < φ v + μ * (lam * ‖v‖) := hcon
              calc _ = (u0 + 1) / (φ v + μ * (lam * ‖v‖)) * (φ v + μ * (lam * ‖v‖)) := by ring
                _ = u0 + 1 := div_mul_cancel₀ _ hD.ne'
            linarith
          refine ⟨(-μ⁻¹) • φ, ?_, ?_⟩
          · refine ContinuousLinearMap.opNorm_le_bound _ hlam fun v => ?_
            rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
            have h1 := hS3 v
            have h2 := hS3 (-v)
            rw [map_neg, norm_neg] at h2
            have hm : 0 < -μ := by linarith
            have e : -μ⁻¹ * φ v = φ v / (-μ) := by field_simp
            rw [e]
            constructor
            · rw [le_div_iff₀ hm]; nlinarith
            · rw [div_le_iff₀ hm]; nlinarith
          · intro u hu
            have := hT' u hu
            rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
            have e : -μ⁻¹ * φ (u - z) = φ (u - z) / (-μ) := by field_simp
            rw [e]
            have ht : φ (u - z) = φ (u - z) / (-μ) * (-μ) := by field_simp
            nlinarith
        have main : ∀ w : V →L[ℝ] ℝ,
            (classRisk X x y κ ρ (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) : EReal) =
              value17 X x y a b κ ρ w := by
          intro w
          apply le_antisymm
          · refine le_iInf fun q => le_iInf fun hq => ?_
            have hpt : ∀ i, ∀ ξ : V × Bool, ξ.1 ∈ X →
                L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1) ≤
                  q.lam * DRLogReg.Reformulation.featureLabelDist κ ξ (x i, y i) + q.slack i := by
              intro i ξ hξ
              obtain ⟨j, hj⟩ := hLex (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)
              obtain ⟨h1, h2, h3, h4⟩ := hq.2 i j
              rw [hj, hd]
              have hnm : 0 ≤ ‖ξ.1 - x i‖ := norm_nonneg _
              by_cases hy : ξ.2 = y i
              · have hs : ((((a j * DRLogReg.Reformulation.sgn (y i)) • w - q.plus i j) ξ.1 : ℝ) : EReal)
                    ≤ support X ((a j * DRLogReg.Reformulation.sgn (y i)) • w - q.plus i j) :=
                  le_iSup₂ (f := fun z (_ : z ∈ X) =>
                    ((((a j * DRLogReg.Reformulation.sgn (y i)) • w - q.plus i j) z : ℝ) : EReal)) ξ.1 hξ
                have h5 := (add_le_add_left hs _).trans h1
                have hreal : ((a j * DRLogReg.Reformulation.sgn (y i)) • w - q.plus i j) ξ.1
                    + (b j + q.plus i j (x i)) ≤ q.slack i := by exact_mod_cast h5
                have hp : q.plus i j (ξ.1 - x i) ≤ q.lam * ‖ξ.1 - x i‖ := by
                  have := (q.plus i j).le_opNorm (ξ.1 - x i)
                  rw [Real.norm_eq_abs] at this
                  exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_right h3 hnm))
                simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
                  map_sub] at hreal hp
                simp only [hy, if_true]
                nlinarith
              · have hs : ((((-a j * DRLogReg.Reformulation.sgn (y i)) • w - q.minus i j) ξ.1 : ℝ) : EReal)
                    ≤ support X ((-a j * DRLogReg.Reformulation.sgn (y i)) • w - q.minus i j) :=
                  le_iSup₂ (f := fun z (_ : z ∈ X) =>
                    ((((-a j * DRLogReg.Reformulation.sgn (y i)) • w - q.minus i j) z : ℝ) : EReal)) ξ.1 hξ
                have h5 := (add_le_add_left hs _).trans h2
                have hreal : ((-a j * DRLogReg.Reformulation.sgn (y i)) • w - q.minus i j) ξ.1
                    + (b j + q.minus i j (x i) - κ * q.lam) ≤ q.slack i := by exact_mod_cast h5
                have hp : q.minus i j (ξ.1 - x i) ≤ q.lam * ‖ξ.1 - x i‖ := by
                  have := (q.minus i j).le_opNorm (ξ.1 - x i)
                  rw [Real.norm_eq_abs] at this
                  exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_right h4 hnm))
                simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
                  map_sub] at hreal hp
                simp only [hy, if_false]
                rw [hsgne _ _ hy]
                nlinarith
            have hs0 : ∀ i, 0 ≤ q.slack i := fun i => (hnonneg _).trans
              (by have := hpt i (x i, y i) (hx i); rw [hd] at this; simpa using this)
            have hobj : 0 ≤ q.lam * ρ + (N : ℝ)⁻¹ * ∑ i, q.slack i := by
              have := hq.1
              have : 0 ≤ ∑ i, q.slack i := Finset.sum_nonneg fun i _ => hs0 i
              positivity
            suffices H : classRisk X x y κ ρ (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) ≤
                ENNReal.ofReal (q.lam * ρ + (N : ℝ)⁻¹ * ∑ i, q.slack i) by
              have := EReal.coe_ennreal_le_coe_ennreal_iff.2 H
              rwa [EReal.coe_ennreal_ofReal, max_eq_left hobj] at this
            have hlam := hq.1
            set ℓ : V × Bool → ℝ := fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1) with hℓ
            set dd := DRLogReg.Reformulation.featureLabelDist (V := V) κ with hdd
            have hsgc : Continuous (fun ξ : V × Bool => DRLogReg.Reformulation.sgn ξ.2) :=
              (continuous_of_discreteTopology (f := DRLogReg.Reformulation.sgn)).comp continuous_snd
            have hℓc : Continuous ℓ := hLc.comp (hsgc.mul (w.continuous.comp continuous_fst))
            have hddc : ∀ ξ, Continuous (fun ξ' => dd ξ ξ') := by
              intro ξ
              simp only [hdd, DRLogReg.Reformulation.featureLabelDist]
              exact (continuous_const.sub continuous_fst).norm.add
                (((continuous_const.mul ((continuous_const.sub hsgc).abs))).div_const _)
            have hddc2 : Continuous (fun z : (V × Bool) × (V × Bool) => dd z.1 z.2) := by
              simp only [hdd, DRLogReg.Reformulation.featureLabelDist]
              exact ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.add
                (((continuous_const.mul ((hsgc.comp continuous_fst).sub
                  (hsgc.comp continuous_snd)).abs)).div_const _)
            set G : V × Bool → ℝ≥0∞ := fun ξ' => ⨆ ξ : {ξ : V × Bool // ξ.1 ∈ X},
              ENNReal.ofReal (ℓ ξ.1 - q.lam * dd ξ.1 ξ') with hG
            have hGm : Measurable G := by
              apply LowerSemicontinuous.measurable
              apply lowerSemicontinuous_iSup
              intro ξ
              exact (ENNReal.continuous_ofReal.comp (continuous_const.sub
                (continuous_const.mul (hddc ξ.1)))).lowerSemicontinuous
            have hGi : ∀ i, G (x i, y i) ≤ ENNReal.ofReal (q.slack i) := by
              intro i
              refine iSup_le fun ξ => ENNReal.ofReal_le_ofReal ?_
              have := hpt i ξ.1 ξ.2
              simp only [hℓ, hdd] at this ⊢
              linarith
            have hbound : ∀ z : (V × Bool) × (V × Bool), z.1.1 ∈ X →
                ENNReal.ofReal (ℓ z.1) ≤ ENNReal.ofReal q.lam * ENNReal.ofReal (dd z.1 z.2) + G z.2 := by
              intro z hz
              have h1 : ENNReal.ofReal (ℓ z.1) ≤ ENNReal.ofReal (q.lam * dd z.1 z.2) +
                  ENNReal.ofReal (ℓ z.1 - q.lam * dd z.1 z.2) := by
                have := ENNReal.ofReal_add_le (p := q.lam * dd z.1 z.2) (q := ℓ z.1 - q.lam * dd z.1 z.2)
                rwa [add_sub_cancel] at this
              rw [← ENNReal.ofReal_mul hlam]
              exact h1.trans (add_le_add_right (le_iSup (fun ξ : {ξ : V × Bool // ξ.1 ∈ X} =>
                ENNReal.ofReal (ℓ ξ.1 - q.lam * dd ξ.1 z.2)) ⟨z.1, hz⟩) _)
            refine iSup₂_le fun Q hQ => iSup_le fun hQX => ?_
            obtain ⟨hQp, hQW⟩ := hQ
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            set δ : ℝ := ε / (q.lam + 1) with hδdef
            have hδ : 0 < δ := by positivity
            have hlt : DRLogReg.Reformulation.wasserstein κ Q (DRLogReg.Reformulation.empirical x y) <
                ENNReal.ofReal ρ + ENNReal.ofReal δ :=
              lt_of_le_of_lt hQW (ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simp [hδ]))
            unfold DRLogReg.Reformulation.wasserstein at hlt
            simp only [iInf_lt_iff] at hlt
            obtain ⟨π, hπ, hπ1, hπ2, hπc⟩ := hlt
            have hmX : MeasurableSet ((X ×ˢ (Set.univ : Set Bool))ᶜ) :=
              (hclosed.measurableSet.prod MeasurableSet.univ).compl
            have hae : ∀ᵐ z ∂π, z.1.1 ∈ X := by
              have h0 : π (Prod.fst ⁻¹' (X ×ˢ (Set.univ : Set Bool))ᶜ) = 0 := by
                rw [← MeasureTheory.Measure.map_apply measurable_fst hmX, hπ1]; exact hQX
              rw [MeasureTheory.ae_iff]
              refine MeasureTheory.measure_mono_null ?_ h0
              intro z hz
              simpa using hz
            have hGint : ∫⁻ z, G z.2 ∂π = (N : ℝ≥0∞)⁻¹ * ∑ i, G (x i, y i) := by
              rw [← MeasureTheory.lintegral_map hGm measurable_snd, hπ2, DRLogReg.Reformulation.empirical,
                MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finset_sum_measure]
              simp [MeasureTheory.lintegral_dirac]
            unfold expected
            rw [← hπ1, MeasureTheory.lintegral_map (f := fun z => ENNReal.ofReal (ℓ z))
              (ENNReal.measurable_ofReal.comp hℓc.measurable) measurable_fst]
            calc ∫⁻ z, ENNReal.ofReal (ℓ z.1) ∂π
                ≤ ∫⁻ z, ENNReal.ofReal q.lam * ENNReal.ofReal (dd z.1 z.2) + G z.2 ∂π :=
                  MeasureTheory.lintegral_mono_ae (hae.mono fun z hz => hbound z hz)
              _ = ENNReal.ofReal q.lam * ∫⁻ z, ENNReal.ofReal (dd z.1 z.2) ∂π + ∫⁻ z, G z.2 ∂π := by
                  rw [MeasureTheory.lintegral_add_right (g := fun z : (V × Bool) × (V × Bool) => G z.2) _
                      (hGm.comp measurable_snd),
                    MeasureTheory.lintegral_const_mul (f := fun z : (V × Bool) × (V × Bool) =>
                      ENNReal.ofReal (dd z.1 z.2)) _ (ENNReal.measurable_ofReal.comp hddc2.measurable)]
              _ ≤ ENNReal.ofReal q.lam * (ENNReal.ofReal ρ + ENNReal.ofReal δ) +
                    (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (q.slack i) := by
                  rw [hGint]
                  gcongr with i
                  · exact hGi i
              _ ≤ ENNReal.ofReal (q.lam * ρ + (N : ℝ)⁻¹ * ∑ i, q.slack i) + ε := by
                  have e1 : (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (q.slack i) =
                      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, q.slack i) := by
                    rw [ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_sum_of_nonneg (fun i _ => hs0 i),
                      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
                  have e2 : ENNReal.ofReal q.lam * (ENNReal.ofReal ρ + ENNReal.ofReal δ) =
                      ENNReal.ofReal (q.lam * ρ) + ENNReal.ofReal (q.lam * δ) := by
                    rw [mul_add, ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul hlam]
                  have e3 : ENNReal.ofReal (q.lam * δ) ≤ ε := by
                    rw [← ENNReal.ofReal_coe_nnreal]
                    apply ENNReal.ofReal_le_ofReal
                    rw [hδdef, mul_div_assoc', div_le_iff₀ (by linarith)]
                    nlinarith [ε.2]
                  have hsum : 0 ≤ (N : ℝ)⁻¹ * ∑ i, q.slack i := by
                    have : 0 ≤ ∑ i, q.slack i := Finset.sum_nonneg fun i _ => hs0 i
                    positivity
                  rw [e1, e2, ENNReal.ofReal_add (by positivity) hsum, add_right_comm]
                  exact add_le_add_right e3 _
          · set ℓ : V × Bool → ℝ := fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1) with hℓ
            set dd := DRLogReg.Reformulation.featureLabelDist (V := V) κ with hdd
            set R := classRisk X x y κ ρ (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) with hR
            by_cases hRtop : R = ⊤
            · rw [hRtop]; simp
            set r := R.toReal with hr
            have hRr : (R : EReal) = (r : EReal) := by
              rw [← ENNReal.ofReal_toReal hRtop, EReal.coe_ennreal_ofReal,
                max_eq_left ENNReal.toReal_nonneg]
            have hsgc : Continuous (fun ξ : V × Bool => DRLogReg.Reformulation.sgn ξ.2) :=
              (continuous_of_discreteTopology (f := DRLogReg.Reformulation.sgn)).comp continuous_snd
            have hℓc : Continuous ℓ := hLc.comp (hsgc.mul (w.continuous.comp continuous_fst))
            have hddc2 : Continuous (fun z : (V × Bool) × (V × Bool) => dd z.1 z.2) := by
              simp only [hdd, DRLogReg.Reformulation.featureLabelDist]
              exact ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.add
                (((continuous_const.mul ((hsgc.comp continuous_fst).sub
                  (hsgc.comp continuous_snd)).abs)).div_const _)
            -- the set of achievable (cost, value) pairs
            set D : Set (ℝ × ℝ) := {p | ∃ π : MeasureTheory.Measure ((V × Bool) × (V × Bool)),
              MeasureTheory.IsProbabilityMeasure π ∧
              π.map Prod.snd = DRLogReg.Reformulation.empirical x y ∧
              (π.map Prod.fst) (X ×ˢ (Set.univ : Set Bool))ᶜ = 0 ∧
              ∫⁻ z, ENNReal.ofReal (dd z.1 z.2) ∂π = ENNReal.ofReal p.1 ∧
              ∫⁻ z, ENNReal.ofReal (ℓ z.1) ∂π = ENNReal.ofReal p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} with hDdef
            have hd' : ∀ ξ ξ' : V × Bool, dd ξ ξ' = ‖ξ.1 - ξ'.1‖ + (if ξ.2 = ξ'.2 then 0 else κ) := hd
            have hmS : MeasurableSet ((X ×ˢ (Set.univ : Set Bool))ᶜ) :=
              (hclosed.measurableSet.prod MeasurableSet.univ).compl
            have hNr : (0:ℝ) < N := by exact_mod_cast hN
            have hddnn : ∀ ξ ξ', 0 ≤ dd ξ ξ' := by
              intro ξ ξ'; rw [hd']; split_ifs <;> positivity
            have hDr : ∀ p ∈ D, p.1 ≤ ρ → p.2 ≤ r := by
              rintro p ⟨π, hprob, hsnd, hsupp, h1, h2, hp1, hp2⟩ hpρ
              have hQp : MeasureTheory.IsProbabilityMeasure (π.map Prod.fst) :=
                MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
              have hW : DRLogReg.Reformulation.wasserstein κ (π.map Prod.fst)
                  (DRLogReg.Reformulation.empirical x y) ≤ ENNReal.ofReal ρ := by
                unfold DRLogReg.Reformulation.wasserstein
                refine (iInf_le _ π).trans ((iInf_le _ hprob).trans ((iInf_le _ rfl).trans
                  ((iInf_le _ hsnd).trans ?_)))
                exact h1.le.trans (ENNReal.ofReal_le_ofReal hpρ)
              have hle : expected (π.map Prod.fst) ℓ ≤ R := by
                rw [hR]
                unfold classRisk
                exact le_iSup₂_of_le (π.map Prod.fst) ⟨hQp, hW⟩ (le_iSup_of_le hsupp le_rfl)
              unfold expected at hle
              rw [MeasureTheory.lintegral_map (f := fun z => ENNReal.ofReal (ℓ z))
                (ENNReal.measurable_ofReal.comp hℓc.measurable) measurable_fst, h2] at hle
              exact (ENNReal.ofReal_le_iff_le_toReal hRtop).1 hle
            have hDconv : Convex ℝ D := by
              rintro p ⟨π1, hp1, hs1, hX1, hd1, hl1, hn1, hn1'⟩ q ⟨π2, hp2, hs2, hX2, hd2, hl2, hn2, hn2'⟩
                α β hα hβ hαβ
              refine ⟨ENNReal.ofReal α • π1 + ENNReal.ofReal β • π2, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
                  MeasureTheory.measure_univ, smul_eq_mul, mul_one]
                rw [← ENNReal.ofReal_add hα hβ, hαβ, ENNReal.ofReal_one]
              · rw [MeasureTheory.Measure.map_add _ _ measurable_snd, MeasureTheory.Measure.map_smul,
                  MeasureTheory.Measure.map_smul, hs1, hs2, ← add_smul, ← ENNReal.ofReal_add hα hβ, hαβ,
                  ENNReal.ofReal_one, one_smul]
              · rw [MeasureTheory.Measure.map_add _ _ measurable_fst, MeasureTheory.Measure.map_smul,
                  MeasureTheory.Measure.map_smul]
                simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, hX1, hX2,
                  smul_eq_mul, mul_zero, add_zero]
              · simp only [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure, hd1,
                  hd2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              · simp only [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure, hl1,
                  hl2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
            have htuple : ∀ ξ' : Fin N → V × Bool, (∀ i, (ξ' i).1 ∈ X) →
                ((N : ℝ)⁻¹ * ∑ i, dd (ξ' i) (x i, y i), (N : ℝ)⁻¹ * ∑ i, ℓ (ξ' i)) ∈ D := by
              intro ξ' hξ'
              have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
              have hconv : ∀ f : Fin N → ℝ, (∀ i, 0 ≤ f i) → (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f i) =
                  ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, f i) := by
                intro f hf
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i),
                  ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
              refine ⟨(N : ℝ≥0∞)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (ξ' i, (x i, y i)), ⟨?_⟩, ?_, ?_,
                ?_, ?_, ?_, ?_⟩
              · simp only [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.coe_finset_sum,
                  Finset.sum_apply, MeasureTheory.measure_univ, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
                exact ENNReal.inv_mul_cancel hNne (ENNReal.natCast_ne_top N)
              · ext s hs
                rw [MeasureTheory.Measure.map_apply measurable_snd hs]
                simp [DRLogReg.Reformulation.empirical, MeasureTheory.Measure.dirac_apply' _ hs,
                  MeasureTheory.Measure.dirac_apply' _ (measurable_snd hs), Set.indicator_apply]
              · rw [MeasureTheory.Measure.map_apply measurable_fst hmS]
                simp [MeasureTheory.Measure.dirac_apply' _ (measurable_fst hmS), hξ']
              · rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
                simp only [MeasureTheory.lintegral_dirac, smul_eq_mul]
                exact hconv _ (fun i => hddnn _ _)
              · rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
                simp only [MeasureTheory.lintegral_dirac, smul_eq_mul]
                exact hconv _ (fun i => hnonneg _)
              · have : 0 ≤ ∑ i, dd (ξ' i) (x i, y i) := Finset.sum_nonneg fun i _ => hddnn _ _
                positivity
              · have : 0 ≤ ∑ i, ℓ (ξ' i) := Finset.sum_nonneg fun i _ => hnonneg _
                positivity
            have hsum0 : (N:ℝ)⁻¹ * ∑ i, dd (x i, y i) (x i, y i) = 0 := by simp [hd']
            have hD0 : ((0:ℝ), (N:ℝ)⁻¹ * ∑ i, ℓ (x i, y i)) ∈ D := by
              have hz : ((N:ℝ)⁻¹ * ∑ i, dd (x i, y i) (x i, y i), (N:ℝ)⁻¹ * ∑ i, ℓ (x i, y i)) ∈ D :=
                htuple _ hx
              rwa [hsum0] at hz
            have hℓ0 : (N:ℝ)⁻¹ * ∑ i, ℓ (x i, y i) ≤ r := hDr _ hD0 hρ
            have hkey : ∃ lam : ℝ, 0 ≤ lam ∧ ∀ ξ' : Fin N → V × Bool, (∀ i, (ξ' i).1 ∈ X) →
                (N : ℝ)⁻¹ * ∑ i, (ℓ (ξ' i) - lam * dd (ξ' i) (x i, y i)) ≤ r - lam * ρ := by
              rcases hρ.lt_or_eq with hρpos | hρ0
              · set U : Set (ℝ × ℝ) := {p | p.1 < ρ ∧ r < p.2} with hU
                have hUo : IsOpen U :=
                  (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
                have hUc : Convex ℝ U := by
                  intro p hp q hq α β hα hβ hαβ
                  simp only [hU, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                    Prod.smul_snd, smul_eq_mul] at hp hq ⊢
                  have e1 : α * ρ + β * ρ = ρ := by rw [← add_mul, hαβ, one_mul]
                  have e2 : α * r + β * r = r := by rw [← add_mul, hαβ, one_mul]
                  rcases hα.lt_or_eq with h | h
                  · constructor
                    · linarith only [mul_lt_mul_of_pos_left hp.1 h, mul_le_mul_of_nonneg_left hq.1.le hβ, e1]
                    · linarith only [mul_lt_mul_of_pos_left hp.2 h, mul_le_mul_of_nonneg_left hq.2.le hβ, e2]
                  · have hb : β = 1 := by linarith only [hαβ, h]
                    subst hb; rw [← h]; simpa using hq
                have hdisj : Disjoint U D := Set.disjoint_left.2 fun p hpU hpD => by
                  have := hDr p hpD hpU.1.le
                  linarith only [hpU.2, this]
                obtain ⟨f, u, hfU, hfD⟩ := geometric_hahn_banach_open hUc hUo hDconv hdisj
                obtain ⟨α, hαdef⟩ : ∃ α, f (1, 0) = α := ⟨_, rfl⟩
                obtain ⟨β, hβdef⟩ : ∃ β, f (0, 1) = β := ⟨_, rfl⟩
                have hf : ∀ p : ℝ × ℝ, f p = α * p.1 + β * p.2 := by
                  intro p
                  have e : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
                  conv_lhs => rw [e]
                  rw [map_add, map_smul, map_smul, hαdef, hβdef, smul_eq_mul, smul_eq_mul]; ring
                have hβ : β ≤ 0 := by
                  by_contra hb
                  push_neg at hb
                  have h1 := hfU (ρ - 1, r + 1 + |u - α * (ρ - 1) - β * (r + 1)| / β)
                    ⟨by dsimp only; linarith only [], by
                      dsimp only; linarith only [div_nonneg (abs_nonneg (u - α * (ρ - 1) - β * (r + 1))) hb.le]⟩
                  rw [hf] at h1
                  simp only at h1
                  have h2 : β * (|u - α * (ρ - 1) - β * (r + 1)| / β) = |u - α * (ρ - 1) - β * (r + 1)| :=
                    mul_div_cancel₀ _ hb.ne'
                  linarith only [h1, h2, le_abs_self (u - α * (ρ - 1) - β * (r + 1))]
                have hα : 0 ≤ α := by
                  by_contra ha
                  push_neg at ha
                  have h1 := hfU (ρ - 1 - |u - α * (ρ - 1) - β * (r + 1)| / (-α), r + 1)
                    ⟨by dsimp only; have : 0 ≤ |u - α * (ρ - 1) - β * (r + 1)| / (-α) :=
                      div_nonneg (abs_nonneg _) (by linarith only [ha])
                        linarith only [this], by dsimp only; linarith only []⟩
                  rw [hf] at h1
                  simp only at h1
                  have h2 : (-α) * (|u - α * (ρ - 1) - β * (r + 1)| / (-α)) =
                      |u - α * (ρ - 1) - β * (r + 1)| := mul_div_cancel₀ _ (by linarith only [ha] : (0:ℝ) < -α).ne'
                  linarith only [h1, h2, le_abs_self (u - α * (ρ - 1) - β * (r + 1))]
                have hβneg : β < 0 := by
                  rcases hβ.lt_or_eq with h | h
                  · exact h
                  · exfalso
                    have h1 := hfD _ hD0
                    have h2 := hfU (ρ / 2, r + 1) ⟨by dsimp only; linarith only [hρpos], by dsimp only; linarith only []⟩
                    rw [hf] at h1 h2
                    simp only at h1 h2
                    rw [h] at h1 h2
                    linarith only [h1, h2, mul_nonneg hα hρpos.le]
                refine ⟨α / (-β), div_nonneg hα (by linarith only [hβneg]), fun ξ' hξ' => ?_⟩
                set p1 := (N : ℝ)⁻¹ * ∑ i, dd (ξ' i) (x i, y i) with hp1
                set p2 := (N : ℝ)⁻¹ * ∑ i, ℓ (ξ' i) with hp2
                have hp : (p1, p2) ∈ D := htuple ξ' hξ'
                have hfp := hfD _ hp
                rw [hf] at hfp
                simp only at hfp
                have hlim : α * ρ + β * r ≤ α * p1 + β * p2 := by
                  by_contra hcon
                  push_neg at hcon
                  have hg : 0 < α * ρ + β * r - (α * p1 + β * p2) := by linarith only [hcon]
                  have hd1 : 0 < α - β + 1 := by linarith only [hα, hβ]
                  have ht : 0 < (α * ρ + β * r - (α * p1 + β * p2)) / (α - β + 1) := div_pos hg hd1
                  have h1 := hfU (ρ - (α * ρ + β * r - (α * p1 + β * p2)) / (α - β + 1),
                    r + (α * ρ + β * r - (α * p1 + β * p2)) / (α - β + 1)) ⟨by dsimp only; linarith only [ht], by dsimp only; linarith only [ht]⟩
                  rw [hf] at h1
                  simp only at h1
                  have h2 : (α * ρ + β * r - (α * p1 + β * p2)) / (α - β + 1) * (α - β + 1) =
                      α * ρ + β * r - (α * p1 + β * p2) := div_mul_cancel₀ _ hd1.ne'
                  linarith only [h1, hfp, h2, ht]
                have hl : α / (-β) * (-β) = α := div_mul_cancel₀ _ (neg_pos.2 hβneg).ne'
                have e : (N : ℝ)⁻¹ * ∑ i, (ℓ (ξ' i) - α / (-β) * dd (ξ' i) (x i, y i)) =
                    p2 - α / (-β) * p1 := by
                  rw [hp1, hp2, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
                rw [e]
                refine le_of_mul_le_mul_right ?_ (neg_pos.2 hβneg)
                have e1 : α / (-β) * (-β) * p1 = α * p1 := by rw [hl]
                have e2 : α / (-β) * (-β) * ρ = α * ρ := by rw [hl]
                linarith only [e1, e2, hlim]
              · obtain ⟨A, hA0, hAL⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ s t, L s ≤ L t + A * |s - t| := by
                  refine ⟨∑ j, |a j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun s t => ?_⟩
                  obtain ⟨j, hj⟩ := hLex s
                  have h1 := hLa t j
                  have h2 : |a j| ≤ ∑ j, |a j| := Finset.single_le_sum (f := fun j => |a j|)
                    (fun j _ => abs_nonneg _) (Finset.mem_univ j)
                  have h3 : a j * (s - t) ≤ |a j| * |s - t| := by rw [← abs_mul]; exact le_abs_self _
                  have h4 : |a j| * |s - t| ≤ (∑ j, |a j|) * |s - t| :=
                    mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
                  rw [hj]; linarith only [h1, h3, h4]
                obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ℓ (x i, !y i) - ℓ (x i, y i) ≤ C :=
                  ⟨∑ k, |ℓ (x k, !y k) - ℓ (x k, y k)|, Finset.sum_nonneg fun k _ => abs_nonneg _,
                    fun i => (le_abs_self _).trans (Finset.single_le_sum
                      (f := fun k => |ℓ (x k, !y k) - ℓ (x k, y k)|) (fun k _ => abs_nonneg _)
                      (Finset.mem_univ i))⟩
                have hCk : 0 ≤ C / κ := div_nonneg hC0 hκ.le
                have hAw : 0 ≤ A * ‖w‖ := mul_nonneg hA0 (norm_nonneg _)
                have hterm : ∀ i (ξ : V × Bool), ℓ ξ - (A * ‖w‖ + C / κ) * dd ξ (x i, y i) ≤ ℓ (x i, y i) := by
                  intro i ξ
                  rcases ξ with ⟨u, c⟩
                  have hsg : |DRLogReg.Reformulation.sgn c| = 1 := by
                    cases c <;> simp [DRLogReg.Reformulation.sgn]
                  have h1 : ℓ (u, c) ≤ ℓ (x i, c) + A * ‖w‖ * ‖u - x i‖ := by
                    have := hAL (DRLogReg.Reformulation.sgn c * w u) (DRLogReg.Reformulation.sgn c * w (x i))
                    have h2 : |DRLogReg.Reformulation.sgn c * w u - DRLogReg.Reformulation.sgn c * w (x i)|
                        ≤ ‖w‖ * ‖u - x i‖ := by
                      rw [← mul_sub, abs_mul, hsg, one_mul, ← map_sub, ← Real.norm_eq_abs]
                      exact w.le_opNorm _
                    have h3 := mul_le_mul_of_nonneg_left h2 hA0
                    show L (DRLogReg.Reformulation.sgn c * w u) ≤
                      L (DRLogReg.Reformulation.sgn c * w (x i)) + A * ‖w‖ * ‖u - x i‖
                    linarith only [this, h3]
                  have hu : 0 ≤ ‖u - x i‖ := norm_nonneg _
                  by_cases hc : c = y i
                  · subst hc
                    have h3 : dd (u, y i) (x i, y i) = ‖u - x i‖ := by rw [hd']; simp
                    rw [h3]
                    have : (A * ‖w‖ + C / κ) * ‖u - x i‖ = A * ‖w‖ * ‖u - x i‖ + C / κ * ‖u - x i‖ := by ring
                    linarith only [h1, this, mul_nonneg hCk hu]
                  · have hc' : c = !y i := (by decide : ∀ c t : Bool, c ≠ t → c = !t) c (y i) hc
                    subst hc'
                    have h3 : dd (u, !y i) (x i, y i) = ‖u - x i‖ + κ := by rw [hd']; simp
                    rw [h3]
                    have : (A * ‖w‖ + C / κ) * (‖u - x i‖ + κ) = A * ‖w‖ * ‖u - x i‖ +
                        C / κ * ‖u - x i‖ + A * ‖w‖ * κ + C / κ * κ := by ring
                    have e : C / κ * κ = C := div_mul_cancel₀ _ hκ.ne'
                    linarith only [h1, this, e, mul_nonneg hCk hu, mul_nonneg hAw hκ.le, hC i]
                refine ⟨A * ‖w‖ + C / κ, by positivity, fun ξ' hξ' => ?_⟩
                rw [← hρ0, mul_zero, sub_zero]
                refine le_trans ?_ hℓ0
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Finset.sum_le_sum fun i _ => hterm i (ξ' i)
            obtain ⟨lam, hlam, hkey⟩ := hkey
            haveI : Nonempty {ξ : V × Bool // ξ.1 ∈ X} := ⟨⟨(x ⟨0, hN⟩, y ⟨0, hN⟩), hx _⟩⟩
            have hbdd : ∀ i, BddAbove (Set.range (fun ξ : {ξ : V × Bool // ξ.1 ∈ X} =>
                ℓ ξ.1 - lam * dd ξ.1 (x i, y i))) := by
              intro i
              refine ⟨(N:ℝ) * (r - lam * ρ), ?_⟩
              rintro _ ⟨ξ, rfl⟩
              set F : Fin N → ℝ := fun k => ℓ (Function.update (fun k => (x k, y k)) i ξ.1 k) -
                lam * dd (Function.update (fun k => (x k, y k)) i ξ.1 k) (x k, y k) with hF
              have h1 := hkey (Function.update (fun k => (x k, y k)) i ξ.1) (by
                intro k
                by_cases hk : k = i
                · subst hk; simpa using ξ.2
                · simpa [Function.update_of_ne hk] using hx k)
              have h2 : ∑ k, F k ≤ N * (r - lam * ρ) := (inv_mul_le_iff₀ hNr).1 h1
              have h3 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ i)
              have h4 : 0 ≤ ∑ k ∈ Finset.univ.erase i, F k := Finset.sum_nonneg fun k hk => by
                have hk' : k ≠ i := Finset.ne_of_mem_erase hk
                simp only [hF, Function.update_of_ne hk']
                rw [hd']
                simp only [sub_self, norm_zero, if_true, add_zero, mul_zero, sub_zero]
                exact hnonneg _
              have h5 : F i = ℓ ξ.1 - lam * dd ξ.1 (x i, y i) := by simp [hF]
              linarith only [h2, h3, h4, h5]
            set s : Fin N → ℝ := fun i => ⨆ ξ : {ξ : V × Bool // ξ.1 ∈ X},
              (ℓ ξ.1 - lam * dd ξ.1 (x i, y i)) with hs
            have hle : ∀ i (ξ : V × Bool), ξ.1 ∈ X → ℓ ξ - lam * dd ξ (x i, y i) ≤ s i :=
              fun i ξ hξ => le_ciSup (hbdd i) (⟨ξ, hξ⟩ : {ξ : V × Bool // ξ.1 ∈ X})
            have hsumle : (N:ℝ)⁻¹ * ∑ i, s i ≤ r - lam * ρ := by
              refine le_of_forall_pos_lt_add fun ε hε => ?_
              have hch : ∀ i, ∃ ξ : {ξ : V × Bool // ξ.1 ∈ X},
                  s i - ε < ℓ ξ.1 - lam * dd ξ.1 (x i, y i) :=
                fun i => exists_lt_of_lt_ciSup (sub_lt_self _ hε)
              choose ξs hξs using hch
              have h1 : ∑ i, (s i - ε) < ∑ i, (ℓ (ξs i).1 - lam * dd (ξs i).1 (x i, y i)) :=
                Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i _ => hξs i)
              have h2 := (inv_mul_le_iff₀ hNr).1 (hkey (fun i => (ξs i).1) (fun i => (ξs i).2))
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at h1
              rw [inv_mul_lt_iff₀ hNr]
              linarith only [h1, h2]
            have hplus : ∀ i j, ∃ p : V →L[ℝ] ℝ, ‖p‖ ≤ lam ∧ ∀ u ∈ X,
                ((a j * DRLogReg.Reformulation.sgn (y i)) • w) u - p (u - x i) ≤ s i - b j := by
              intro i j
              refine hsand lam hlam _ (x i) _ (hx i) fun u hu => ?_
              have h1 := hle i (u, y i) hu
              have h2 := hLa (DRLogReg.Reformulation.sgn (y i) * w u) j
              have h3 : dd (u, y i) (x i, y i) = ‖u - x i‖ := by rw [hd']; simp
              rw [h3] at h1
              have h4 : ℓ (u, y i) = L (DRLogReg.Reformulation.sgn (y i) * w u) := rfl
              rw [h4] at h1
              simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
              linarith only [h1, h2]
            have hminus : ∀ i j, ∃ p : V →L[ℝ] ℝ, ‖p‖ ≤ lam ∧ ∀ u ∈ X,
                ((-a j * DRLogReg.Reformulation.sgn (y i)) • w) u - p (u - x i) ≤ s i - b j + κ * lam := by
              intro i j
              refine hsand lam hlam _ (x i) _ (hx i) fun u hu => ?_
              have h1 := hle i (u, !y i) hu
              have h2 := hLa (DRLogReg.Reformulation.sgn (!y i) * w u) j
              have h3 : dd (u, !y i) (x i, y i) = ‖u - x i‖ + κ := by rw [hd']; simp
              have h4 : DRLogReg.Reformulation.sgn (!y i) = - DRLogReg.Reformulation.sgn (y i) :=
                hsgne _ _ (by simp)
              rw [h3] at h1
              have h5 : ℓ (u, !y i) = L (DRLogReg.Reformulation.sgn (!y i) * w u) := rfl
              rw [h5, h4] at h1
              rw [h4] at h2
              simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
              linarith only [h1, h2]
            choose P hP1 hP2 using hplus
            choose M hM1 hM2 using hminus
            have hsup : ∀ (c : V →L[ℝ] ℝ) (t : ℝ), (∀ u ∈ X, c u ≤ t) → support X c ≤ (t : EReal) :=
              fun c t h => iSup₂_le fun u hu => EReal.coe_le_coe_iff.2 (h u hu)
            have hfeas : feasible17 X x y a b κ w ⟨lam, s, P, M⟩ := by
              refine ⟨hlam, fun i j => ⟨?_, ?_, hP1 i j, hM1 i j⟩⟩
              · have := hsup ((a j * DRLogReg.Reformulation.sgn (y i)) • w - P i j)
                  (s i - b j - P i j (x i)) (fun u hu => by
                    have := hP2 i j u hu
                    simp only [ContinuousLinearMap.sub_apply, map_sub] at this ⊢
                    linarith only [this])
                calc _ ≤ ((s i - b j - P i j (x i) : ℝ) : EReal) + ((b j + P i j (x i) : ℝ) : EReal) :=
                      add_le_add_left this _
                  _ = (s i : EReal) := by rw [← EReal.coe_add]; congr 1; ring
              · have := hsup ((-a j * DRLogReg.Reformulation.sgn (y i)) • w - M i j)
                  (s i - b j + κ * lam - M i j (x i)) (fun u hu => by
                    have := hM2 i j u hu
                    simp only [ContinuousLinearMap.sub_apply, map_sub] at this ⊢
                    linarith only [this])
                calc _ ≤ ((s i - b j + κ * lam - M i j (x i) : ℝ) : EReal) +
                      ((b j + M i j (x i) - κ * lam : ℝ) : EReal) := add_le_add_left this _
                  _ = (s i : EReal) := by rw [← EReal.coe_add]; congr 1; ring
            rw [hRr]
            refine (iInf₂_le (⟨lam, s, P, M⟩ : Program17 V N J) hfeas).trans ?_
            exact EReal.coe_le_coe_iff.2 (by dsimp only; linarith only [hsumle])
        exact ⟨main, iInf_congr main⟩
