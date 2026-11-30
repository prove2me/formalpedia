-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:30:50.014296+00:00
-- url     : https://prove2.me/submissions/6344746e-93ab-46e7-8efb-81527c100c8c

import Mathlib
import Definitions.hex_fc.hex_d2.Def_RegMT_Classif_Supplement_Perturbation

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n N : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ) × ℝ) (hN : 0 < N) (z : Fin N → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (w : Fin n → ℝ) :
    normRisk Set.univ z ρ (fun ξ => |RegMT.Regress.pairing e w ξ|) =
      ENNReal.ofReal (empiricalAbs z (RegMT.Regress.pairing e w) + ρ * ‖RegMT.Regress.pairing e w‖) ∧
    bestAbs z ρ (RegMT.Regress.pairing e w) =
      ENNReal.ofReal (max (empiricalAbs z (RegMT.Regress.pairing e w) -
        ρ * ‖RegMT.Regress.pairing e w‖) 0) := by
          classical
          generalize RegMT.Regress.pairing e w = r
          have hNpos : (0:ℝ) < N := by exact_mod_cast hN
          have hNinv : ((N:ℝ≥0∞))⁻¹ = ENNReal.ofReal ((N:ℝ)⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
          have hrm : Measurable (fun ξ : E => ENNReal.ofReal |r ξ|) := by fun_prop
          -- lintegral against the empirical distribution
          have hemp : ∀ g : E → ℝ≥0∞, Measurable g →
              ∫⁻ ξ, g ξ ∂(WassersteinDRO.Duality.empiricalDistribution z) = (N:ℝ≥0∞)⁻¹ * ∑ i, g (z i) := by
            intro g hg
            simp only [WassersteinDRO.Duality.empiricalDistribution]
            rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
            simp [MeasureTheory.lintegral_dirac' _ hg]
          have hM : ∫⁻ ξ, ENNReal.ofReal |r ξ| ∂(WassersteinDRO.Duality.empiricalDistribution z)
              = ENNReal.ofReal (empiricalAbs z r) := by
            rw [hemp _ hrm, empiricalAbs, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), hNinv]
          have hsumR : ∀ a : Fin N → ℝ, (∀ i, 0 ≤ a i) →
              (N:ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (a i) = ENNReal.ofReal ((N:ℝ)⁻¹ * ∑ i, a i) := by
            intro a ha
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), hNinv]
          have hterm : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → 0 ≤ c → ENNReal.ofReal (1 - a) * ENNReal.ofReal b
              + ENNReal.ofReal a * ENNReal.ofReal c = ENNReal.ofReal ((1 - a) * b + a * c) := by
            intro a b c ha ha1 hb hc
            have h1a : 0 ≤ 1 - a := by linarith
            rw [← ENNReal.ofReal_mul' hb, ← ENNReal.ofReal_mul ha, ENNReal.ofReal_add (by positivity) (by positivity)]
          have hcons : ∀ (s : ℝ) (d : Fin N → E), 0 ≤ s → s ≤ 1 →
              s * ((N:ℝ)⁻¹ * ∑ i, ‖d i‖) ≤ ρ →
              ∃ Q ∈ WassersteinDRO.Duality.ambiguitySet ρ 1 Set.univ
                  (WassersteinDRO.Duality.empiricalDistribution z),
                expected Q (fun ξ => |r ξ|) =
                  ENNReal.ofReal ((N:ℝ)⁻¹ * ∑ i, ((1 - s) * |r (z i)| + s * |r (z i + d i)|)) := by
            intro s d hs0 hs1 hcost
            let Q : MeasureTheory.Measure E := (N:ℝ≥0∞)⁻¹ • ∑ i, (ENNReal.ofReal (1 - s) •
              MeasureTheory.Measure.dirac (z i) + ENNReal.ofReal s • MeasureTheory.Measure.dirac (z i + d i))
            let π : MeasureTheory.Measure (E × E) := (N:ℝ≥0∞)⁻¹ • ∑ i, (ENNReal.ofReal (1 - s) •
              MeasureTheory.Measure.dirac (z i, z i) +
                ENNReal.ofReal s • MeasureTheory.Measure.dirac (z i + d i, z i))
            have hlin : ∀ g : E → ℝ≥0∞, Measurable g → ∫⁻ ξ, g ξ ∂Q =
                (N:ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal (1 - s) * g (z i) + ENNReal.ofReal s * g (z i + d i)) := by
              intro g hg
              simp only [Q]
              rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
              simp [MeasureTheory.lintegral_dirac' _ hg]
            have hlinπ : ∀ g : E × E → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂π =
                (N:ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal (1 - s) * g (z i, z i) +
                  ENNReal.ofReal s * g (z i + d i, z i)) := by
              intro g hg
              simp only [π]
              rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
              simp [MeasureTheory.lintegral_dirac' _ hg]
            have hfst : π.map Prod.fst = Q := by
              simp only [π, Q]
              rw [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_finset_sum' measurable_fst.aemeasurable]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MeasureTheory.Measure.map_add _ _ measurable_fst, MeasureTheory.Measure.map_smul,
                MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' measurable_fst,
                MeasureTheory.Measure.map_dirac' measurable_fst]
            have hsnd : π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z := by
              simp only [π, WassersteinDRO.Duality.empiricalDistribution]
              rw [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_finset_sum' measurable_snd.aemeasurable]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MeasureTheory.Measure.map_add _ _ measurable_snd, MeasureTheory.Measure.map_smul,
                MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' measurable_snd,
                MeasureTheory.Measure.map_dirac' measurable_snd, ← add_smul, ← ENNReal.ofReal_add (by linarith) hs0]
              simp
            refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_⟩
            · have := hlin (fun _ => 1) measurable_const
              simp only [MeasureTheory.lintegral_const, one_mul, mul_one] at this
              rw [this]
              simp_rw [← ENNReal.ofReal_add (by linarith : (0:ℝ) ≤ 1 - s) hs0]
              simp only [sub_add_cancel, ENNReal.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
              exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)
            · simp
            · unfold WassersteinDRO.Duality.wassersteinDistance
              simp only [div_one, ENNReal.rpow_one, Real.rpow_one]
              refine iInf₂_le_of_le π ⟨hfst, hsnd⟩ ?_
              rw [hlinπ _ (by fun_prop)]
              simp only [sub_self, norm_zero, add_sub_cancel_left]
              simp_rw [hterm s 0 _ hs0 hs1 le_rfl (norm_nonneg _)]
              rw [hsumR _ (fun i => by have := norm_nonneg (d i); nlinarith)]
              apply ENNReal.ofReal_le_ofReal
              calc (N:ℝ)⁻¹ * ∑ i, ((1 - s) * 0 + s * ‖d i‖) = s * ((N:ℝ)⁻¹ * ∑ i, ‖d i‖) := by
                    simp only [mul_zero, zero_add, ← Finset.mul_sum]; ring
                _ ≤ ρ := hcost
            · unfold expected
              rw [hlin _ hrm]
              simp_rw [hterm s _ _ hs0 hs1 (abs_nonneg _) (abs_nonneg _)]
              exact hsumR _ (fun i => by
                have := abs_nonneg (r (z i)); have := abs_nonneg (r (z i + d i))
                have : 0 ≤ 1 - s := by linarith
                positivity)
          have hbound : ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet ρ 1 Set.univ
              (WassersteinDRO.Duality.empiricalDistribution z),
              expected Q (fun ξ => |r ξ|) ≤ ENNReal.ofReal (empiricalAbs z r) +
                  ENNReal.ofReal ‖r‖ * ENNReal.ofReal ρ ∧
              ENNReal.ofReal (empiricalAbs z r) ≤ expected Q (fun ξ => |r ξ|) +
                  ENNReal.ofReal ‖r‖ * ENNReal.ofReal ρ := by
            intro Q hQ
            obtain ⟨-, -, hW⟩ := hQ
            unfold WassersteinDRO.Duality.wassersteinDistance at hW
            simp only [div_one, ENNReal.rpow_one, Real.rpow_one] at hW
            -- transfer lemma
            have htrans : ∀ a A : ℝ≥0∞, (∀ π : MeasureTheory.Measure (E × E),
                π.map Prod.fst = Q ∧ π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z →
                a ≤ A + ENNReal.ofReal ‖r‖ * ∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) →
                a ≤ A + ENNReal.ofReal ‖r‖ * ENNReal.ofReal ρ := by
              intro a A hπ
              by_cases h0 : ENNReal.ofReal ‖r‖ = 0
              · have hlt : (⨅ (π : MeasureTheory.Measure (E × E)) (_ : π.map Prod.fst = Q ∧
                    π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z),
                    ∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) < ⊤ :=
                  lt_of_le_of_lt hW ENNReal.ofReal_lt_top
                obtain ⟨π, hπ'⟩ := iInf_lt_iff.mp hlt
                obtain ⟨hc, -⟩ := iInf_lt_iff.mp hπ'
                have := hπ π hc
                rw [h0, zero_mul, add_zero] at this
                rw [h0, zero_mul, add_zero]
                exact this
              · calc a ≤ ⨅ (π : MeasureTheory.Measure (E × E)) (_ : π.map Prod.fst = Q ∧
                    π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z),
                    (A + ENNReal.ofReal ‖r‖ * ∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) :=
                      le_iInf₂ fun π hc => hπ π hc
                  _ = A + ENNReal.ofReal ‖r‖ * ⨅ (π : MeasureTheory.Measure (E × E)) (_ : π.map Prod.fst = Q ∧
                    π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z),
                    ∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π := by
                      simp_rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top, ENNReal.add_iInf]
                  _ ≤ A + ENNReal.ofReal ‖r‖ * ENNReal.ofReal ρ := by gcongr
            have hpt1 : ∀ a b : E, |r a| ≤ |r b| + ‖r‖ * ‖a - b‖ := by
              intro a b
              have h1 : r a = r b + r (a - b) := by rw [map_sub]; ring
              have h2 : |r (a - b)| ≤ ‖r‖ * ‖a - b‖ := by
                have := r.le_opNorm (a - b); rwa [Real.norm_eq_abs] at this
              rw [h1]; exact (abs_add_le _ _).trans (by linarith)
            have hmeas1 : Measurable (fun x : E × E => ENNReal.ofReal |r x.1|) := by fun_prop
            have hmeas2 : Measurable (fun x : E × E => ENNReal.ofReal |r x.2|) := by fun_prop
            have hmeas3 : Measurable (fun x : E × E => ENNReal.ofReal ‖x.1 - x.2‖) := by fun_prop
            have hE1 : ∀ π : MeasureTheory.Measure (E × E), π.map Prod.fst = Q →
                expected Q (fun ξ => |r ξ|) = ∫⁻ x, ENNReal.ofReal |r x.1| ∂π := by
              intro π h
              rw [expected, ← h, MeasureTheory.lintegral_map hrm measurable_fst]
            have hE2 : ∀ π : MeasureTheory.Measure (E × E),
                π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z →
                ENNReal.ofReal (empiricalAbs z r) = ∫⁻ x, ENNReal.ofReal |r x.2| ∂π := by
              intro π h
              rw [← hM, ← h, MeasureTheory.lintegral_map hrm measurable_snd]
            constructor
            · refine htrans _ _ fun π ⟨h1, h2⟩ => ?_
              rw [hE1 π h1, hE2 π h2, ← MeasureTheory.lintegral_const_mul _ hmeas3,
                ← MeasureTheory.lintegral_add_left hmeas2]
              refine MeasureTheory.lintegral_mono fun x => ?_
              rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (hpt1 _ _)
            · refine htrans _ _ fun π ⟨h1, h2⟩ => ?_
              rw [hE1 π h1, hE2 π h2, ← MeasureTheory.lintegral_const_mul _ hmeas3,
                ← MeasureTheory.lintegral_add_left hmeas1]
              refine MeasureTheory.lintegral_mono fun x => ?_
              rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have := hpt1 x.2 x.1
              rwa [norm_sub_rev] at this
          have hatt : ∃ x0 : E, ‖x0‖ ≤ 1 ∧ r x0 = ‖r‖ := by
            by_cases hr0 : r = 0
            · exact ⟨0, by simp, by simp [hr0]⟩
            · have : Nontrivial E := by
                by_contra h
                rw [not_nontrivial_iff_subsingleton] at h
                apply hr0
                ext x
                rw [Subsingleton.elim x 0]; simp
              obtain ⟨x0, hx0, hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
                (NormedSpace.sphere_nonempty.mpr zero_le_one) r.continuous.continuousOn
              have hx0n : ‖x0‖ = 1 := by simpa using hx0
              have hmax' : ∀ y : E, ‖y‖ = 1 → r y ≤ r x0 := fun y hy =>
                isMaxOn_iff.mp hmax y (by simpa using hy)
              have hnn : 0 ≤ r x0 := by
                have := hmax' (-x0) (by rw [norm_neg, hx0n]); rw [map_neg] at this; linarith
              refine ⟨x0, hx0n.le, le_antisymm ?_ ?_⟩
              · have := r.le_opNorm x0
                rw [Real.norm_eq_abs, hx0n, mul_one] at this
                exact (le_abs_self _).trans this
              · refine r.opNorm_le_bound hnn fun x => ?_
                by_cases hx : x = 0
                · simp [hx]
                · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
                  set y : E := ‖x‖⁻¹ • x with hy
                  have hyn : ‖y‖ = 1 := by
                    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
                  have h1 := hmax' y hyn
                  have h2 := hmax' (-y) (by rw [norm_neg, hyn])
                  rw [map_neg] at h2
                  have hxy : r x = ‖x‖ * r y := by
                    rw [hy, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul]
                  rw [Real.norm_eq_abs, hxy, abs_mul, abs_norm, mul_comm]
                  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, h1⟩) hxn.le
          obtain ⟨x0, hx0, hrx0⟩ := hatt
          have hMnn : 0 ≤ empiricalAbs z r := by unfold empiricalAbs; positivity
          constructor
          · unfold normRisk
            apply le_antisymm
            · refine iSup₂_le fun Q hQ => ?_
              refine (hbound Q hQ).1.trans (le_of_eq ?_)
              rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add hMnn (by positivity),
                mul_comm ‖r‖ ρ]
            · have hcost : 1 * ((N:ℝ)⁻¹ * ∑ i, ‖ρ • (if 0 ≤ r (z i) then x0 else -x0)‖) ≤ ρ := by
                rw [one_mul]
                have : ∀ i, ‖ρ • (if 0 ≤ r (z i) then x0 else -x0)‖ ≤ ρ := by
                  intro i
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
                  have : ‖(if 0 ≤ r (z i) then x0 else -x0)‖ ≤ 1 := by split_ifs <;> simp [hx0]
                  nlinarith
                calc (N:ℝ)⁻¹ * ∑ i, ‖ρ • (if 0 ≤ r (z i) then x0 else -x0)‖
                    ≤ (N:ℝ)⁻¹ * ∑ _i : Fin N, ρ :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => this i) (by positivity)
                  _ = ρ := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      field_simp
              obtain ⟨Q, hQ, hval⟩ := hcons 1 (fun i => ρ • (if 0 ≤ r (z i) then x0 else -x0))
                zero_le_one le_rfl hcost
              refine le_iSup₂_of_le Q hQ (le_of_eq ?_)
              rw [hval]
              congr 1
              have key : ∀ i, |r (z i + ρ • (if 0 ≤ r (z i) then x0 else -x0))| = |r (z i)| + ρ * ‖r‖ := by
                intro i
                split_ifs with h
                · rw [map_add, map_smul, hrx0, smul_eq_mul, abs_of_nonneg (by positivity), abs_of_nonneg h]
                · push Not at h
                  rw [map_add, map_smul, map_neg, hrx0, smul_eq_mul, abs_of_neg h,
                    abs_of_nonpos (by nlinarith [norm_nonneg r])]
                  ring
              simp only [sub_self, zero_mul, zero_add, one_mul, key, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, empiricalAbs]
              field_simp
          · unfold bestAbs
            apply le_antisymm
            · by_cases hc : ‖r‖ = 0
              · obtain ⟨Q, hQ, hval⟩ := hcons 0 (fun _ => 0) le_rfl zero_le_one (by simp; exact hρ)
                refine iInf₂_le_of_le Q hQ (le_of_eq ?_)
                rw [hval, hc, mul_zero]
                simp only [sub_zero, max_eq_left hMnn]
                simp [empiricalAbs]
              · have hcpos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
                set M := empiricalAbs z r with hMdef
                set d : Fin N → E := fun i => (-(r (z i) / ‖r‖)) • x0 with hd_def
                have hd : ∀ i, r (z i + d i) = 0 := by
                  intro i
                  simp only [hd_def, map_add, map_smul, hrx0, smul_eq_mul]
                  field_simp
                  ring
                have hdn : ∀ i, ‖d i‖ ≤ |r (z i)| / ‖r‖ := by
                  intro i
                  simp only [hd_def, norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_norm]
                  exact mul_le_of_le_one_right (by positivity) hx0
                have hsumd : (N:ℝ)⁻¹ * ∑ i, ‖d i‖ ≤ M / ‖r‖ := by
                  calc (N:ℝ)⁻¹ * ∑ i, ‖d i‖ ≤ (N:ℝ)⁻¹ * ∑ i, |r (z i)| / ‖r‖ :=
                        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdn i) (by positivity)
                    _ = M / ‖r‖ := by rw [hMdef, empiricalAbs, ← Finset.sum_div]; ring
                by_cases hMc : M ≤ ρ * ‖r‖
                · obtain ⟨Q, hQ, hval⟩ := hcons 1 d zero_le_one le_rfl (by
                    rw [one_mul]
                    refine hsumd.trans ?_
                    rw [div_le_iff₀ hcpos]; exact hMc)
                  refine iInf₂_le_of_le Q hQ ?_
                  rw [hval]
                  apply ENNReal.ofReal_le_ofReal
                  simp only [hd, abs_zero, mul_zero, sub_self, zero_mul, add_zero, Finset.sum_const_zero]
                  exact le_max_right _ _
                · push Not at hMc
                  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hMc
                  have hs0 : 0 ≤ ρ * ‖r‖ / M := by positivity
                  have hs1 : ρ * ‖r‖ / M ≤ 1 := by rw [div_le_one hMpos]; exact hMc.le
                  obtain ⟨Q, hQ, hval⟩ := hcons (ρ * ‖r‖ / M) d hs0 hs1 (by
                    calc ρ * ‖r‖ / M * ((N:ℝ)⁻¹ * ∑ i, ‖d i‖) ≤ ρ * ‖r‖ / M * (M / ‖r‖) :=
                          mul_le_mul_of_nonneg_left hsumd hs0
                      _ = ρ := by field_simp)
                  refine iInf₂_le_of_le Q hQ ?_
                  rw [hval]
                  apply ENNReal.ofReal_le_ofReal
                  refine le_max_of_le_left (le_of_eq ?_)
                  simp only [hd, abs_zero, mul_zero, add_zero]
                  have hM' : (N:ℝ)⁻¹ * ∑ i, |r (z i)| = M := rfl
                  rw [← Finset.mul_sum, mul_left_comm, hM', sub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne']
            · refine le_iInf₂ fun Q hQ => ?_
              have h := (hbound Q hQ).2
              rcases le_total (empiricalAbs z r - ρ * ‖r‖) 0 with h0 | h0
              · rw [max_eq_right h0, ENNReal.ofReal_zero]; exact bot_le
              · rw [max_eq_left h0, ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, mul_comm ρ,
                  ENNReal.ofReal_mul (norm_nonneg _)]
                exact h
