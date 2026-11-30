-- Prove2me | solution 1 for EkelandVP.Constraints.Supplement.palais_smale_existence
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:29.273913+00:00
-- url     : https://prove2.me/submissions/8e745b95-11c7-4a4c-8887-951d4ded5cf7

import Mathlib
import Definitions.hex_79.hex_02.Def_EkelandVP_Constraints_Supplement_riemannianManifold
import Definitions.hex_f6.hex_df.Def_EkelandVP_Constraints_Supplement_conditionC
set_option autoImplicit false

open Manifold Bundle
open scoped ContDiff Bundle

open EkelandVP
open EkelandVP.Constraints
open EkelandVP.Constraints.Supplement

/-- Corrected Palais–Smale existence theorem: a bounded-below C¹ function satisfying the
literal condition (C) attains its greatest lower bound on every connected component.
On a connected manifold this is the printed conclusion; the componentwise form is what
survives the disconnected counterexample `palais_smale_counterexample`. -/
theorem solution (D : CompleteStrongRiemannian) (F : D.M → ℝ)
    (hF : ContMDiff 𝓘(ℝ, D.H) 𝓘(ℝ) 1 F)
    (hC : ConditionC F (differentialNorm D F))
    (hbdd : BddBelow (Set.range F)) (x₀ : D.M) :
    ∃ x ∈ connectedComponent x₀, ∀ y ∈ connectedComponent x₀, F x ≤ F y := by
      set C := connectedComponent x₀ with hCdef
      set s := differentialNorm D F with hs
      have hFc : Continuous F := hF.continuous
      have hCne : (F '' C).Nonempty := ⟨F x₀, x₀, mem_connectedComponent, rfl⟩
      have hCbdd : BddBelow (F '' C) := hbdd.mono (Set.image_subset_range _ _)
      set m := sInf (F '' C) with hm
      have hmle : ∀ y ∈ C, m ≤ F y := fun y hy => csInf_le hCbdd ⟨y, hy, rfl⟩
      by_contra hcon
      push Not at hcon
      have hlt : ∀ y ∈ C, m < F y := by
        intro y hy
        rcases (hmle y hy).lt_or_eq with h | h
        · exact h
        · exfalso
          obtain ⟨z, hz, hz'⟩ := hcon y hy
          exact absurd (h ▸ hmle z hz) (not_le.2 hz')
      have hnear : ∀ ε > 0, ∃ y ∈ C, F y < m + ε := by
        intro ε hε
        obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt hCne (lt_add_of_pos_right m hε)
        exact ⟨y, hy, h⟩
      have hs0 : ∀ x, 0 ≤ s x := fun x => norm_nonneg (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F x)
      haveI hLC : LocallyConnectedSpace D.M := ChartedSpace.locallyConnectedSpace D.H D.M
      have hCopen : IsOpen C := isOpen_connectedComponent
      have hCclosed : IsClosed C := isClosed_connectedComponent
      -- (E) Ekeland's principle on the closed set C
      have hE : ∀ lam > (0:ℝ), ∀ ε > (0:ℝ), ∃ z ∈ C, F z < m + ε ∧
          ∀ y ∈ C, ENNReal.ofReal (F z - F y) ≤ ENNReal.ofReal lam * edist z y := by
        intro lam hlam ε hε
        have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
        have hlt' : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
        set S : D.M → Set D.M := fun x =>
          {y | y ∈ C ∧ ENNReal.ofReal lam * edist x y ≤ ENNReal.ofReal (F x - F y)} with hSdef
        have hSC : ∀ x, S x ⊆ C := fun x y hy => hy.1
        have hSself : ∀ x ∈ C, x ∈ S x := fun x hx => ⟨hx, by simp⟩
        have hSclosed : ∀ x, IsClosed (S x) := by
          intro x
          show IsClosed (C ∩ {y | ENNReal.ofReal lam * edist x y ≤ ENNReal.ofReal (F x - F y)})
          refine hCclosed.inter (isClosed_le ?_ ?_)
          · exact ENNReal.continuous_const_mul hlt' |>.comp (continuous_const.edist continuous_id)
          · exact ENNReal.continuous_ofReal.comp (continuous_const.sub hFc)
        have hSle : ∀ x y, y ∈ S x → F y ≤ F x := by
          intro x y hy
          by_contra h
          push Not at h
          have h1 : ENNReal.ofReal (F x - F y) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
          have h2 := hy.2
          rw [h1, nonpos_iff_eq_zero, mul_eq_zero] at h2
          rcases h2 with h2 | h2
          · exact hl0 h2
          · rw [edist_eq_zero] at h2
            subst h2
            exact lt_irrefl _ h
        have hStrans : ∀ x y w, y ∈ S x → w ∈ S y → w ∈ S x := by
          intro x y w hy hw
          refine ⟨hw.1, ?_⟩
          have a1 := hSle x y hy
          have a2 := hSle y w hw
          calc ENNReal.ofReal lam * edist x w
              ≤ ENNReal.ofReal lam * (edist x y + edist y w) := by gcongr; exact edist_triangle _ _ _
            _ = ENNReal.ofReal lam * edist x y + ENNReal.ofReal lam * edist y w := mul_add _ _ _
            _ ≤ ENNReal.ofReal (F x - F y) + ENNReal.ofReal (F y - F w) := add_le_add hy.2 hw.2
            _ = ENNReal.ofReal (F x - F w) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
        have hnext : ∀ (n : ℕ) (x : D.M), ∃ y, x ∈ C → (y ∈ S x ∧
            ∀ w ∈ S x, F y ≤ F w + 1 / ((n:ℝ) + 1)) := by
          intro n x
          by_cases hx : x ∈ C
          · have hne : (F '' S x).Nonempty := ⟨F x, x, hSself x hx, rfl⟩
            have hbd : BddBelow (F '' S x) := ⟨m, by
              rintro _ ⟨w, hw, rfl⟩; exact hmle w (hSC x hw)⟩
            obtain ⟨_, ⟨y, hy, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt hne
              (lt_add_of_pos_right (sInf (F '' S x)) (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity))
            refine ⟨y, fun _ => ⟨hy, fun w hw => ?_⟩⟩
            have := csInf_le hbd ⟨w, hw, rfl⟩
            linarith
          · exact ⟨x, fun h => absurd h hx⟩
        choose g hg using hnext
        obtain ⟨x0, hx0C, hx0F⟩ := hnear ε hε
        let x : ℕ → D.M := fun n => Nat.rec x0 (fun k xk => g k xk) n
        have hx0 : x 0 = x0 := rfl
        have hxs : ∀ n, x (n + 1) = g n (x n) := fun n => rfl
        have hxC : ∀ n, x n ∈ C := by
          intro n
          induction n with
          | zero => exact hx0C
          | succ k ih => rw [hxs]; exact hSC _ (hg k (x k) ih).1
        have hxS1 : ∀ n, x (n + 1) ∈ S (x n) := fun n => by rw [hxs]; exact (hg n (x n) (hxC n)).1
        have hxSk : ∀ n k, x (n + k) ∈ S (x n) := by
          intro n k
          induction k with
          | zero => exact hSself _ (hxC n)
          | succ k ih => exact hStrans _ _ _ ih (hxS1 (n + k))
        have hanti : Antitone (fun n => F (x n)) := by
          apply antitone_nat_of_succ_le
          intro n; exact hSle _ _ (hxS1 n)
        have hbdd' : BddBelow (Set.range (fun n => F (x n))) :=
          ⟨m, by rintro _ ⟨n, rfl⟩; exact hmle _ (hxC n)⟩
        have hFcauchy : CauchySeq (fun n => F (x n)) :=
          (tendsto_atTop_ciInf hanti hbdd').cauchySeq
        have hcauchy : CauchySeq x := by
          rw [EMetric.cauchySeq_iff_NNReal]
          intro δ hδ
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hFcauchy (lam * δ) (by positivity)
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn
          rw [Real.dist_eq, abs_lt] at h1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          have h2 := (hxSk N k).2
          rw [edist_comm]
          have h3 : ENNReal.ofReal (F (x N) - F (x (N + k))) < ENNReal.ofReal lam * (δ : ENNReal) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hlam.le]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
          exact (ENNReal.mul_right_strictMono hl0 hlt').lt_iff_lt.1 (h2.trans_lt h3)
        obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
        have hzS : ∀ n, z ∈ S (x n) := by
          intro n
          apply (hSclosed (x n)).mem_of_tendsto hz
          rw [Filter.eventually_atTop]
          refine ⟨n, fun k hk => ?_⟩
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
          exact hxSk n j
        have hzC : z ∈ C := hSC _ (hzS 0)
        have hzmin : ∀ y ∈ S z, F z ≤ F y := by
          intro y hy
          have key : ∀ n : ℕ, F z ≤ F y + 1 / ((n:ℝ) + 1) := by
            intro n
            have a1 := hSle _ _ (hzS (n + 1))
            have a2 := (hg n (x n) (hxC n)).2 y (hStrans _ _ _ (hzS n) hy)
            rw [← hxs] at a2
            linarith
          by_contra hc
          push Not at hc
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
          linarith [key n]
        refine ⟨z, hzC, ?_, ?_⟩
        · have := hSle _ _ (hzS 0)
          rw [hx0] at this
          linarith
        · intro y hy
          by_contra hc
          push Not at hc
          have hyS : y ∈ S z := ⟨hy, hc.le⟩
          have := hzmin y hyS
          rw [ENNReal.ofReal_of_nonpos (show F z - F y ≤ 0 by linarith)] at hc
          simp at hc
      -- (S) slope estimate at a local Ekeland point
      have hS : ∀ z : D.M, ∀ lam > (0:ℝ),
          (∀ᶠ y in nhds z, ENNReal.ofReal (F z - F y) ≤ ENNReal.ofReal lam * edist z y) →
          s z ≤ 2 * lam := by
        intro z lam hlam hev
        have hcont : IsContinuousRiemannianBundle D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) := by
          obtain ⟨g, hg, hg'⟩ := (D.smoothMetric).exists_contMDiff
          exact ⟨g, hg.continuous, hg'⟩
        set φ := extChartAt 𝓘(ℝ, D.H) z with hφ
        set p := φ z with hp
        set L := mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F z with hL
        have hG : HasFDerivAt (F ∘ φ.symm) (L : D.H →L[ℝ] ℝ) p := by
          have h := ((hF z).mdifferentiableAt one_ne_zero).hasMFDerivAt
          have h2 := h.2
          simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
            modelWithCornersSelf_coe, Set.range_id] at h2
          exact hasFDerivWithinAt_univ.mp h2
        have hφz : φ.symm p = z := extChartAt_to_inv z
        have hK : ∀ v : D.H, ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
            edist z (φ.symm (p + t • v)) ≤
              ENNReal.ofReal (2 * (t * ‖(show TangentSpace 𝓘(ℝ, D.H) z from v)‖)) := by
          intro v
          have hU := eventually_norm_symmL_trivializationAt_comp_self_lt D.H
            (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z one_lt_two
          have hU' := Filter.inter_mem hU (chart_source_mem_nhds D.H z)
          have hpre : φ.symm ⁻¹' ({y | ‖((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).symmL ℝ y)
              ∘L ((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).continuousLinearMapAt ℝ z)‖ < 2}
              ∩ (chartAt D.H z).source) ∩ φ.target ∈ nhds p := by
            refine Filter.inter_mem ?_ (extChartAt_target_mem_nhds z)
            apply (continuousAt_extChartAt_symm z).preimage_mem_nhds
            simpa [p, φ] using hU'
          obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
          have hη : Filter.Tendsto (fun t : ℝ => p + t • v) (nhds 0) (nhds p) := by
            have : Continuous (fun t : ℝ => p + t • v) := by fun_prop
            simpa using this.tendsto 0
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (hη.eventually (Metric.ball_mem_nhds p hρ))] with t ht htb
          set w : D.H := t • v with hw
          let η : ℝ → D.H := fun u => p + u • w
          let γ := φ.symm ∘ η
          have hseg : Set.Icc (0:ℝ) 1 ⊆ η ⁻¹' Metric.ball p ρ := by
            intro u hu
            have := (convex_ball p ρ).segment_subset (Metric.mem_ball_self hρ) htb
            apply this
            refine ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, ?_⟩
            simp only [η, w]
            module
          have η_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, D.H) 1 η (Set.Icc 0 1) := by
            apply ContMDiff.contMDiffOn
            rw [contMDiff_iff_contDiff]
            fun_prop
          have hγ0 : γ 0 = z := by simp [γ, η, hφz]
          have hγ1 : γ 1 = φ.symm (p + t • v) := by simp [γ, η, w]
          have hmain : riemannianEDist 𝓘(ℝ, D.H) z (φ.symm (p + t • v)) ≤
              pathELength 𝓘(ℝ, D.H) γ 0 1 := by
            rw [← hγ0, ← hγ1]
            apply riemannianEDist_le_pathELength _ rfl rfl zero_le_one
            exact (contMDiffOn_extChartAt_symm z).comp η_smooth
              (fun u hu => (hball (hseg hu)).2)
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, D.H)) z]
          refine hmain.trans ?_
          rw [pathELength_eq_lintegral_mfderivWithin_Icc]
          have hclm : (trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).continuousLinearMapAt ℝ z
              = ContinuousLinearMap.id ℝ _ := by
            rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source D.H z)]
            exact mfderiv_extChartAt_self
          have hpt : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, D.H) γ (Set.Icc 0 1) u 1‖ₑ ≤
              ENNReal.ofReal (2 * (t * ‖(show TangentSpace 𝓘(ℝ, D.H) z from v)‖)) := by
            intro u hu
            have hηu := hball (hseg hu)
            have hT : η u ∈ φ.target := hηu.2
            have hsrc : γ u ∈ (chartAt D.H z).source := hηu.1.2
            have hUu := hηu.1.1
            have hder : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, D.H) γ (Set.Icc 0 1) u =
                (mfderivWithin 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) φ.symm (Set.range 𝓘(ℝ, D.H)) (η u)) ∘L
                  (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, D.H) η (Set.Icc 0 1) u) := by
              apply mfderivWithin_comp
              · exact mdifferentiableWithinAt_extChartAt_symm hT
              · exact η_smooth.mdifferentiableOn one_ne_zero u hu
              · intro x hx
                exact extChartAt_target_subset_range z (hball (hseg hx)).2
              · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
                exact uniqueDiffOn_Icc zero_lt_one u hu
            have hη1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, D.H) η (Set.Icc 0 1) u 1 = w := by
              rw [mfderivWithin_eq_fderivWithin]
              have : HasDerivAt η ((1:ℝ) • w) u := ((hasDerivAt_id u).smul_const w).const_add p
              rw [this.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
              simp only [ContinuousLinearMap.smulRight_apply, one_smul]
              exact one_smul ℝ w
            have hφγ : φ (γ u) = η u := φ.right_inv hT
            have hsymm := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, D.H)) hsrc
            rw [hφγ] at hsymm
            rw [hder, ContinuousLinearMap.comp_apply, hη1, ← hsymm]
            have hUu' : ‖((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).symmL ℝ (γ u))
              ∘L ((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).continuousLinearMapAt ℝ z)‖ < 2 :=
              hUu
            have heq : ((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).symmL ℝ (γ u)) w =
                (((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).symmL ℝ (γ u))
                ∘L ((trivializationAt D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) z).continuousLinearMapAt ℝ z))
                  (show TangentSpace 𝓘(ℝ, D.H) z from w) := by
              rw [ContinuousLinearMap.comp_apply, hclm]; rfl
            erw [heq]
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            have hwn : ‖(show TangentSpace 𝓘(ℝ, D.H) z from w)‖ =
                t * ‖(show TangentSpace 𝓘(ℝ, D.H) z from v)‖ := by
              have : (show TangentSpace 𝓘(ℝ, D.H) z from w) = t • (show TangentSpace 𝓘(ℝ, D.H) z from v) := rfl
              rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
            calc _ ≤ _ * ‖(show TangentSpace 𝓘(ℝ, D.H) z from w)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 2 * ‖(show TangentSpace 𝓘(ℝ, D.H) z from w)‖ := by gcongr
              _ = _ := by rw [hwn]
          calc _ ≤ ∫⁻ u in Set.Icc (0:ℝ) 1,
                ENNReal.ofReal (2 * (t * ‖(show TangentSpace 𝓘(ℝ, D.H) z from v)‖)) :=
                MeasureTheory.setLIntegral_mono' measurableSet_Icc hpt
            _ = _ := by simp [Real.volume_Icc]
        have hdir : ∀ v : D.H, -(@id ℝ (L v)) ≤ 2 * lam * ‖@id (TangentSpace 𝓘(ℝ, D.H) z) v‖ := by
          intro v
          set nv := ‖@id (TangentSpace 𝓘(ℝ, D.H) z) v‖ with hnv
          have hnv0 : 0 ≤ nv := norm_nonneg _
          set g : ℝ → ℝ := fun t => F (φ.symm (p + t • v)) with hg
          have hg0 : g 0 = F z := by simp [g, hφz]
          have hgd : HasDerivAt g (L v) 0 := by
            have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
              simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
            have h2 : HasFDerivAt (F ∘ φ.symm) (L : D.H →L[ℝ] ℝ) (p + (0:ℝ) • v) := by
              simpa using hG
            exact h2.comp_hasDerivAt (0:ℝ) h1
          have htend : Filter.Tendsto (fun t : ℝ => φ.symm (p + t • v)) (nhds 0) (nhds z) := by
            have hc : Filter.Tendsto (fun t : ℝ => p + t • v) (nhds 0) (nhds p) := by
              have : Continuous (fun t : ℝ => p + t • v) := by fun_prop
              simpa using this.tendsto 0
            have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, D.H)) z).tendsto.comp hc
            simpa [hφz, φ, p, Function.comp_def] using this
          have hev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), g 0 - g t ≤ lam * (2 * (t * nv)) := by
            filter_upwards [hK v, nhdsWithin_le_nhds (htend.eventually hev), self_mem_nhdsWithin]
              with t h1 h2 ht
            have ht' : (0:ℝ) < t := ht
            have h3 := h2.trans (mul_le_mul_right h1 _)
            rw [← ENNReal.ofReal_mul hlam.le] at h3
            rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
            rw [hg0]
            exact h3
          have hsl := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => ne_of_gt ht))
          have hlow : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), -(2 * lam * nv) ≤ slope g 0 t := by
            filter_upwards [hev2, self_mem_nhdsWithin] with t h ht
            have ht' : (0:ℝ) < t := ht
            rw [slope_def_field, sub_zero, le_div_iff₀ ht']
            nlinarith
          have := ge_of_tendsto hsl hlow
          exact neg_le.mpr this
        show differentialNorm D F z ≤ 2 * lam
        unfold differentialNorm
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        have h1 := hdir v
        have h2 := hdir (-v)
        have hLn : @id ℝ (L (-v)) = -(@id ℝ (L v)) := map_neg L v
        have hnn : ‖@id (TangentSpace 𝓘(ℝ, D.H) z) (-v)‖ = ‖@id (TangentSpace 𝓘(ℝ, D.H) z) v‖ :=
          norm_neg (@id (TangentSpace 𝓘(ℝ, D.H) z) v)
        rw [hLn, hnn, neg_neg] at h2
        have hn : ‖L v‖ = |@id ℝ (L v)| := by
          rw [norm_tangentSpace_vectorSpace]; rfl
        have hv : ‖v‖ = ‖@id (TangentSpace 𝓘(ℝ, D.H) z) v‖ := rfl
        rw [← hL, hn, hv, abs_le]
        constructor <;> linarith
      -- (A) Ekeland + slope estimate
      have hA : ∀ ε > 0, ∃ z ∈ C, F z < m + ε ∧ s z < ε := by
        intro ε hε
        obtain ⟨z, hz, hzF, hzE⟩ := hE (ε / 3) (by positivity) ε hε
        refine ⟨z, hz, hzF, ?_⟩
        have := hS z (ε / 3) (by positivity)
          (Filter.mem_of_superset (hCopen.mem_nhds hz) (fun y hy => hzE y hy))
        linarith
      -- (B) no noncritical points with small slope near the bottom, for some threshold
      have hB : ∃ ε > 0, ∀ y ∈ C, F y < m + ε → s y < ε → s y = 0 := by
        by_contra hB
        push Not at hB
        have hy : ∀ n : ℕ, ∃ y ∈ C, F y < m + 1 / (n + 1) ∧ s y < 1 / (n + 1) ∧ s y ≠ 0 :=
          fun n => hB _ (by positivity)
        choose y hyC hyF hys hys0 using hy
        have hbound : ∃ B : ℝ, ∀ x ∈ Set.range y, |F x| ≤ B := by
          refine ⟨|m| + 1, ?_⟩
          rintro _ ⟨n, rfl⟩
          have h1 := hlt _ (hyC n)
          have h2 := hyF n
          have h3 : (1 : ℝ) / (n + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
          rw [abs_le]; constructor <;> [skip; skip] <;>
            cases abs_cases m <;> linarith
        have hnot : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.range y, δ ≤ s x := by
          rintro ⟨δ, hδ, h⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          have := h _ ⟨n, rfl⟩
          linarith [hys n]
        obtain ⟨p, hp, hp0⟩ := hC _ hbound hnot
        have hpC : p ∈ C := by
          have : closure (Set.range y) ⊆ C :=
            (isClosed_connectedComponent).closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact hyC n)
          exact this hp
        have hmp := hlt p hpC
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hmp)
        -- neighbourhood where F > m + 1/(N+1)
        have hU : {x | m + 1 / ((N:ℝ) + 1) < F x} ∈ nhds p :=
          (isOpen_lt continuous_const hFc).mem_nhds (by simp only [Set.mem_ofPred_eq]; linarith)
        have hfin : closure (Set.range y) ∩ {x | m + 1 / ((N:ℝ) + 1) < F x} ⊆
            y '' (Set.Iio N) := by
          have hsplit : Set.range y ⊆ y '' Set.Iio N ∪ {x | F x ≤ m + 1 / ((N:ℝ) + 1)} := by
            rintro _ ⟨n, rfl⟩
            by_cases hn : n < N
            · exact Or.inl ⟨n, hn, rfl⟩
            · right
              have h1 : (1:ℝ) / (n + 1) ≤ 1 / (N + 1) := by
                apply one_div_le_one_div_of_le (by positivity)
                exact_mod_cast (by omega : N + 1 ≤ n + 1)
              show F (y n) ≤ _
              linarith [hyF n]
          have hcl : IsClosed (y '' Set.Iio N ∪ {x | F x ≤ m + 1 / ((N:ℝ) + 1)}) :=
            ((Set.finite_Iio N).image y).isClosed.union (isClosed_le hFc continuous_const)
          rintro x ⟨hx1, hx2⟩
          rcases hcl.closure_subset_iff.2 hsplit hx1 with h | h
          · exact h
          · exact absurd (show m + 1 / ((N:ℝ) + 1) < F x from hx2) (not_lt.2 h)
        obtain ⟨n, -, rfl⟩ := hfin ⟨hp, mem_of_mem_nhds hU⟩
        exact hys0 n hp0
      obtain ⟨ε₀, hε₀, hB⟩ := hB
      -- (C) plateau argument
      have hsz : ∀ y, s y = 0 ↔ mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y = 0 := fun y =>
        norm_eq_zero (a := mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y)
      have hC1 : ∀ b, s b = 0 → ∀ δ > (0:ℝ), ∀ᶠ y in nhds b, s y < δ := by
        intro b hb δ hδ
        set e := extChartAt 𝓘(ℝ, D.H) b with he
        have hrange : Set.range (𝓘(ℝ, D.H)) = Set.univ := ModelWithCorners.range_eq_univ _
        have htgt : IsOpen e.target := isOpen_extChartAt_target b
        have hGcd : ContDiffOn ℝ 1 (F ∘ e.symm) e.target := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm b)
        have hGd : ∀ u ∈ e.target, DifferentiableAt ℝ (F ∘ e.symm) u := fun u hu =>
          (hGcd.differentiableOn one_ne_zero u hu).differentiableAt (htgt.mem_nhds hu)
        have hMF : ∀ y, MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) F y := fun y =>
          hF.mdifferentiableAt one_ne_zero
        have f3 : ∀ u ∈ e.target, fderiv ℝ (F ∘ e.symm) u =
            (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F (e.symm u)).comp
              (mfderivWithin 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e.symm (Set.range 𝓘(ℝ, D.H)) u) := by
          intro u hu
          have hU : UniqueMDiffWithinAt 𝓘(ℝ, D.H) (Set.range 𝓘(ℝ, D.H)) u := by
            rw [hrange]; exact uniqueMDiffWithinAt_univ _
          rw [← mfderiv_comp_mfderivWithin u (hMF _) (mdifferentiableWithinAt_extChartAt_symm hu) hU,
            hrange, mfderivWithin_univ, mfderiv_eq_fderiv]
        have f4 : ∀ y ∈ e.source, mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y =
            (fderiv ℝ (F ∘ e.symm) (e y)).comp (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y) := by
          intro y hy
          have hey : e y ∈ e.target := e.map_source hy
          have heq : F =ᶠ[nhds y] (F ∘ e.symm) ∘ e := by
            filter_upwards [extChartAt_source_mem_nhds' (I := 𝓘(ℝ, D.H)) hy] with w hw
            simp [e.left_inv hw]
          have h1 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) (F ∘ e.symm) (e y) := by
            rw [mdifferentiableAt_iff_differentiableAt]; exact hGd _ hey
          have h2 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y :=
            mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, D.H))])
          rw [heq.mfderiv_eq, mfderiv_comp y h1 h2, mfderiv_eq_fderiv]; rfl
        have hbs : b ∈ e.source := mem_extChartAt_source b
        have : IsContinuousRiemannianBundle D.H (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x) := by
          obtain ⟨g, hg, hg'⟩ := (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ, D.H) 0 D.H
            (fun x : D.M => TangentSpace 𝓘(ℝ, D.H) x)).exists_contMDiff
          exact ⟨g, hg.continuous, hg'⟩
        obtain ⟨K, hK, hKev⟩ := eventually_norm_mfderiv_extChartAt_lt 𝓘(ℝ, D.H) b
        have hcontd : ContinuousAt (fderiv ℝ (F ∘ e.symm)) (e b) :=
          (hGcd.continuousOn_fderiv_of_isOpen htgt le_rfl).continuousAt
            (htgt.mem_nhds (mem_extChartAt_target b))
        have hG0 : fderiv ℝ (F ∘ e.symm) (e b) = 0 := by
          rw [f3 _ (mem_extChartAt_target b), e.left_inv hbs, (hsz b).1 hb]
          ext v; rfl
        have hev : ∀ᶠ y in nhds b, ‖fderiv ℝ (F ∘ e.symm) (e y)‖ < δ / K := by
          have h1 := (hcontd.comp (continuousAt_extChartAt (I := 𝓘(ℝ, D.H)) b)).norm
          have h2 : ‖(fderiv ℝ (F ∘ e.symm) ∘ e) b‖ < δ / K := by
            simp only [Function.comp_apply, hG0, norm_zero]; positivity
          exact h1.eventually (eventually_lt_nhds h2)
        filter_upwards [hev, hKev, extChartAt_source_mem_nhds (I := 𝓘(ℝ, D.H)) b] with y hy hyK hys
        have hle : s y ≤ ‖fderiv ℝ (F ∘ e.symm) (e y)‖ * K := by
          show ‖mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y‖ ≤ _
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
          have hv : mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y v =
              fderiv ℝ (F ∘ e.symm) (e y) (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y v) := by
            rw [f4 y hys]; rfl
          rw [norm_tangentSpace_vectorSpace, hv]
          let w : D.H := mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y v
          have hK'' : ‖w‖ ≤ K * ‖v‖ := by
            letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, D.H) (e y)) :=
              normedAddCommGroupTangentSpaceVectorSpace (e y)
            letI : NormedSpace ℝ (TangentSpace 𝓘(ℝ, D.H) (e y)) :=
              normedSpaceTangentSpaceVectorSpace (e y)
            exact ContinuousLinearMap.le_of_opNorm_le _ hyK.le v
          calc _ ≤ ‖fderiv ℝ (F ∘ e.symm) (e y)‖ * ‖w‖ := (fderiv ℝ (F ∘ e.symm) (e y)).le_opNorm w
            _ ≤ ‖fderiv ℝ (F ∘ e.symm) (e y)‖ * (K * ‖v‖) := by gcongr
            _ = _ := by ring
        calc s y ≤ ‖fderiv ℝ (F ∘ e.symm) (e y)‖ * K := hle
          _ < δ / K * K := by gcongr
          _ = δ := by field_simp
      have hC2 : ∀ b, s b ≠ 0 → ∀ᶠ y in nhds b, s y ≠ 0 := by
        intro b hb
        set e := extChartAt 𝓘(ℝ, D.H) b with he
        have hrange : Set.range (𝓘(ℝ, D.H)) = Set.univ := ModelWithCorners.range_eq_univ _
        have htgt : IsOpen e.target := isOpen_extChartAt_target b
        have hGcd : ContDiffOn ℝ 1 (F ∘ e.symm) e.target := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm b)
        have hGd : ∀ u ∈ e.target, DifferentiableAt ℝ (F ∘ e.symm) u := fun u hu =>
          (hGcd.differentiableOn one_ne_zero u hu).differentiableAt (htgt.mem_nhds hu)
        have hMF : ∀ y, MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) F y := fun y =>
          hF.mdifferentiableAt one_ne_zero
        have f3 : ∀ u ∈ e.target, fderiv ℝ (F ∘ e.symm) u =
            (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F (e.symm u)).comp
              (mfderivWithin 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e.symm (Set.range 𝓘(ℝ, D.H)) u) := by
          intro u hu
          have hU : UniqueMDiffWithinAt 𝓘(ℝ, D.H) (Set.range 𝓘(ℝ, D.H)) u := by
            rw [hrange]; exact uniqueMDiffWithinAt_univ _
          rw [← mfderiv_comp_mfderivWithin u (hMF _) (mdifferentiableWithinAt_extChartAt_symm hu) hU,
            hrange, mfderivWithin_univ, mfderiv_eq_fderiv]
        have f4 : ∀ y ∈ e.source, mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y =
            (fderiv ℝ (F ∘ e.symm) (e y)).comp (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y) := by
          intro y hy
          have hey : e y ∈ e.target := e.map_source hy
          have heq : F =ᶠ[nhds y] (F ∘ e.symm) ∘ e := by
            filter_upwards [extChartAt_source_mem_nhds' (I := 𝓘(ℝ, D.H)) hy] with w hw
            simp [e.left_inv hw]
          have h1 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) (F ∘ e.symm) (e y) := by
            rw [mdifferentiableAt_iff_differentiableAt]; exact hGd _ hey
          have h2 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y :=
            mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, D.H))])
          rw [heq.mfderiv_eq, mfderiv_comp y h1 h2, mfderiv_eq_fderiv]; rfl
        have hbs : b ∈ e.source := mem_extChartAt_source b
        have hG0 : fderiv ℝ (F ∘ e.symm) (e b) ≠ 0 := by
          intro h
          apply hb
          rw [hsz, f4 b hbs, h]
          ext v; rfl
        have hcontd : ContinuousAt (fderiv ℝ (F ∘ e.symm)) (e b) :=
          (hGcd.continuousOn_fderiv_of_isOpen htgt le_rfl).continuousAt
            (htgt.mem_nhds (mem_extChartAt_target b))
        have hev : ∀ᶠ y in nhds b, fderiv ℝ (F ∘ e.symm) (e y) ≠ 0 :=
          (hcontd.comp (continuousAt_extChartAt (I := 𝓘(ℝ, D.H)) b)).eventually_ne hG0
        filter_upwards [hev, extChartAt_source_mem_nhds (I := 𝓘(ℝ, D.H)) b] with y hy hy'
        intro h0
        apply hy
        rw [f3 _ (e.map_source hy'), e.left_inv hy', (hsz y).1 h0]
        ext v; rfl
      have hC3 : ∀ b, (∀ᶠ y in nhds b, s y = 0) → ∀ᶠ y in nhds b, F y = F b := by
        intro b hb
        set e := extChartAt 𝓘(ℝ, D.H) b with he
        have hrange : Set.range (𝓘(ℝ, D.H)) = Set.univ := ModelWithCorners.range_eq_univ _
        have htgt : IsOpen e.target := isOpen_extChartAt_target b
        have hGcd : ContDiffOn ℝ 1 (F ∘ e.symm) e.target := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm b)
        have hGd : ∀ u ∈ e.target, DifferentiableAt ℝ (F ∘ e.symm) u := fun u hu =>
          (hGcd.differentiableOn one_ne_zero u hu).differentiableAt (htgt.mem_nhds hu)
        have hMF : ∀ y, MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) F y := fun y =>
          hF.mdifferentiableAt one_ne_zero
        have f3 : ∀ u ∈ e.target, fderiv ℝ (F ∘ e.symm) u =
            (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F (e.symm u)).comp
              (mfderivWithin 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e.symm (Set.range 𝓘(ℝ, D.H)) u) := by
          intro u hu
          have hU : UniqueMDiffWithinAt 𝓘(ℝ, D.H) (Set.range 𝓘(ℝ, D.H)) u := by
            rw [hrange]; exact uniqueMDiffWithinAt_univ _
          rw [← mfderiv_comp_mfderivWithin u (hMF _) (mdifferentiableWithinAt_extChartAt_symm hu) hU,
            hrange, mfderivWithin_univ, mfderiv_eq_fderiv]
        have f4 : ∀ y ∈ e.source, mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ) F y =
            (fderiv ℝ (F ∘ e.symm) (e y)).comp (mfderiv 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y) := by
          intro y hy
          have hey : e y ∈ e.target := e.map_source hy
          have heq : F =ᶠ[nhds y] (F ∘ e.symm) ∘ e := by
            filter_upwards [extChartAt_source_mem_nhds' (I := 𝓘(ℝ, D.H)) hy] with w hw
            simp [e.left_inv hw]
          have h1 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ) (F ∘ e.symm) (e y) := by
            rw [mdifferentiableAt_iff_differentiableAt]; exact hGd _ hey
          have h2 : MDifferentiableAt 𝓘(ℝ, D.H) 𝓘(ℝ, D.H) e y :=
            mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, D.H))])
          rw [heq.mfderiv_eq, mfderiv_comp y h1 h2, mfderiv_eq_fderiv]; rfl
        have hz : ∀ᶠ u in nhds (e b), u ∈ e.target ∧ fderiv ℝ (F ∘ e.symm) u = 0 := by
          have hcont : ContinuousAt e.symm (e b) := continuousAt_extChartAt_symm b
          have hb' : ∀ᶠ u in nhds (e b), s (e.symm u) = 0 := by
            apply hcont.eventually (p := fun y => s y = 0)
            rw [he, extChartAt_to_inv]; exact hb
          filter_upwards [htgt.mem_nhds (mem_extChartAt_target b), hb'] with u hu hu'
          refine ⟨hu, ?_⟩
          rw [f3 u hu, (hsz _).1 hu', ContinuousLinearMap.zero_comp]
          rfl
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hz
        have hconst : ∀ u ∈ Metric.ball (e b) r, (F ∘ e.symm) u = (F ∘ e.symm) (e b) := fun u hu =>
          (Metric.isOpen_ball).is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
            (fun w hw => (hGd w (hball hw).1).differentiableWithinAt) (fun w hw => (hball hw).2) hu
            (Metric.mem_ball_self hr)
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, D.H)) b,
          (continuousAt_extChartAt (I := 𝓘(ℝ, D.H)) b).preimage_mem_nhds
            (Metric.ball_mem_nhds _ hr)] with y hy hy'
        have := hconst _ hy'
        simp only [Function.comp_apply] at this
        rwa [e.left_inv hy, he, extChartAt_to_inv] at this
      obtain ⟨z, hzC, hzF, hzs⟩ := hA ε₀ hε₀
      have hz0 : s z = 0 := hB z hzC hzF hzs
      set T : Set D.M := {y | y ∈ C ∧ F y = F z ∧ s y = 0} with hT
      have hTopen : IsOpen T := by
        rw [isOpen_iff_mem_nhds]
        rintro y ⟨hyC, hyF, hy0⟩
        have hev0 : ∀ᶠ w in nhds y, s w = 0 := by
          filter_upwards [hCopen.mem_nhds hyC, hC1 y hy0 ε₀ hε₀,
            (isOpen_lt hFc continuous_const).mem_nhds (show F y < m + ε₀ by rw [hyF]; exact hzF)]
            with w hwC hws hwF
          exact hB w hwC hwF hws
        filter_upwards [hCopen.mem_nhds hyC, hev0, hC3 y hev0] with w hwC hw0 hwF
        exact ⟨hwC, hwF.trans hyF, hw0⟩
      have hTclosed : IsClosed T := by
        rw [← closure_subset_iff_isClosed]
        intro b hb
        have hbC : b ∈ C := hCclosed.closure_subset_iff.2 (fun y hy => hy.1) hb
        have hbF : F b = F z := by
          have : closure T ⊆ {y | F y = F z} :=
            (isClosed_eq hFc continuous_const).closure_subset_iff.2 (fun y hy => hy.2.1)
          exact this hb
        refine ⟨hbC, hbF, ?_⟩
        by_contra hb0
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hb _ (hC2 b hb0)
        exact hw1 hw2.2.2
      have hCT : C ⊆ T := (isPreconnected_connectedComponent).subset_isClopen
        ⟨hTclosed, hTopen⟩ ⟨z, hzC, hzC, rfl, hz0⟩
      obtain ⟨w, hwC, hwlt⟩ := hcon z hzC
      have := (hCT hwC).2.1
      linarith
