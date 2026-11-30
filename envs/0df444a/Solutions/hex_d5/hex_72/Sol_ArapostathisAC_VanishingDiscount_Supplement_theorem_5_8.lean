-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:51.170254+00:00
-- url     : https://prove2.me/submissions/55ae96d9-845b-4d0b-bb01-dfa6eaeea327

import Mathlib
import Definitions.hex_c4.hex_f6.Def_ArapostathisAC_VanishingDiscount_CMP
import Definitions.hex_d2.hex_fd.Def_ArapostathisAC_VanishingDiscount_StationaryChain
import Definitions.hex_4c.hex_00.Def_ArapostathisAC_VanishingDiscount_Supplement_Recurrence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.VanishingDiscount

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 5.8 (p. 306). Under the Lyapunov condition of Assumption 5.13 (possibly unbounded
nonnegative costs), there exists an AC-optimal `f ∈ Π_SD`. -/
theorem solution {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) (hL : Assumption513 M) :
    ∃ f : StationaryPolicy M, IsAvgOptimal M f := by
      set_option maxHeartbeats 0 in
        set_option backward.isDefEq.respectTransparency false in
          classical
          obtain ⟨w, hw, hdrift, hcont, hkill⟩ := hL
          have hex : Nonempty (StationaryPolicy M) :=
            ⟨⟨fun i => Classical.choose (M.U_nonempty i),
              fun i => Classical.choose_spec (M.U_nonempty i)⟩⟩
          have hinit (π : Policy M) (i : ℕ) : IsProbabilityMeasure (initMeasure π i) := by
            unfold initMeasure
            exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable
          have hmarg0 (π : Policy M) (i : ℕ) :
              (pathMeasure M π i).map (fun ω => ω 0) = initMeasure π i := by
            unfold pathMeasure Kernel.trajMeasure
            have he : (fun ω : ℕ → ℕ × A => ω 0) =
                (fun x : (j : Finset.Iic 0) → ℕ × A => x ⟨0, by simp⟩) ∘
                  Preorder.frestrictLe 0 := rfl
            rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
              Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
              Kernel.partialTraj_le le_rfl, Measure.deterministic_comp_eq_map]
            change Measure.map (fun x : (j : Finset.Iic 0) → ℕ × A => x ⟨0, by simp⟩)
              (Measure.map id _) = _
            rw [Measure.map_id, Measure.map_map (measurable_pi_apply _) (by fun_prop)]
            exact Measure.map_id
          have hstep (π : Policy M) (i t : ℕ) (g : (ℕ × A) → ℝ≥0∞)
              (hg : Measurable g) :
              (∫⁻ ω, g (ω (t + 1)) ∂pathMeasure M π i) =
              ∫⁻ ω, ∫⁻ y, g y ∂stepKernel M π t (Preorder.frestrictLe t ω)
                ∂pathMeasure M π i := by
            letI := hinit π i
            have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
              (X := fun _ => ℕ × A) (μ₀ := initMeasure π i) (κ := stepKernel M π) (a := t)
            have he := congrArg (fun μ => ∫⁻ p, g p.2 ∂μ) hh
            rw [Measure.lintegral_compProd (show Measurable (fun p : ((j : Finset.Iic t) → ℕ × A) × (ℕ × A) => g p.2) from hg.comp measurable_snd),
              lintegral_map (f := fun p : ((j : Finset.Iic t) → ℕ × A) × (ℕ × A) => g p.2) (hg.comp measurable_snd) (by fun_prop)] at he
            change (∫⁻ x, ∫⁻ y, g y ∂stepKernel M π t x
              ∂(pathMeasure M π i).map (Preorder.frestrictLe t)) = _ at he
            rw [lintegral_map (f := fun x => ∫⁻ y, g y ∂stepKernel M π t x)
              hg.lintegral_kernel (Preorder.measurable_frestrictLe t)] at he
            exact he.symm
          have hjoint (π : Policy M) (i t : ℕ)
              (g : ((j : Finset.Iic t) → ℕ × A) × (ℕ × A) → ℝ≥0∞)
              (hg : Measurable g) :
              (∫⁻ ω, g (Preorder.frestrictLe t ω, ω (t + 1)) ∂pathMeasure M π i) =
              ∫⁻ ω, ∫⁻ y, g (Preorder.frestrictLe t ω, y)
                ∂stepKernel M π t (Preorder.frestrictLe t ω) ∂pathMeasure M π i := by
            haveI := hinit π i
            have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
              (X := fun _ => ℕ × A) (μ₀ := initMeasure π i) (κ := stepKernel M π) (a := t)
            have he := congrArg (fun μ => ∫⁻ p, g p ∂μ) hh
            rw [Measure.lintegral_compProd hg, lintegral_map hg (by fun_prop)] at he
            rw [lintegral_map (f := fun x => ∫⁻ y, g (x, y) ∂stepKernel M π t x)
              hg.lintegral_kernel_prod_right' (Preorder.measurable_frestrictLe t)] at he
            exact he.symm
          have hstate (π : Policy M) (t : ℕ) (hist : (j : Finset.Iic t) → ℕ × A)
              (v : ℕ → ℝ≥0∞) :
              (∫⁻ y, v y.1 ∂stepKernel M π t hist) =
              ∑' j, M.P (lastPair t hist) {j} * v j := by
            unfold stepKernel
            erw [Kernel.lintegral_compProd (f := fun y : ℕ × A => v y.1) _ _ _
              ((measurable_from_top (f := v)).comp measurable_fst)]
            simp only [Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
            rw [lintegral_countable']
            congr 1
            funext j
            exact mul_comm _ _
          have hsumMeas (v : ℕ → ℝ≥0∞) :
              Measurable (fun p : ℕ × A => ∑' k, M.P p {k} * v k) :=
            Measurable.ennreal_tsum (fun k =>
              (M.P.measurable_coe (measurableSet_singleton k)).mul_const (v k))
          have hkill1 (f : StationaryPolicy M) (i j : ℕ) :
              killedPow M f 1 i j = if j = 0 then 0 else M.P (i, f.1 i) {j} := by
            have he : {ω : ℕ → ℕ × A | (∀ t, 1 ≤ t → t ≤ 1 → (ω t).1 ≠ 0) ∧
                (ω 1).1 = j} = {ω | (ω 1).1 ≠ 0 ∧ (ω 1).1 = j} := by
              ext ω
              simp only [Set.mem_setOf_eq]
              constructor
              · exact fun h => ⟨h.1 1 le_rfl le_rfl, h.2⟩
              · rintro ⟨h, hj⟩
                exact ⟨fun t ht ht' => (Nat.le_antisymm ht' ht) ▸ h, hj⟩
            have hm : MeasurableSet {p : ℕ × A | p.1 ≠ 0 ∧ p.1 = j} := by
              measurability
            let v : ℕ → ℝ≥0∞ := fun k => if k ≠ 0 ∧ k = j then 1 else 0
            have hv : Measurable v := measurable_from_top
            unfold killedPow
            rw [he]
            rw [← lintegral_indicator_one (s := {ω : ℕ → ℕ × A | (ω 1).1 ≠ 0 ∧ (ω 1).1 = j})
              (hm.preimage (measurable_pi_apply 1))]
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_setOf_eq]
            change (∫⁻ ω, v (ω 1).1 ∂pathMeasure M f.toPolicy i) = _
            rw [hstep f.toPolicy i 0 (fun p : ℕ × A => v p.1) (hv.comp measurable_fst)]
            simp_rw [hstate]
            change (∫⁻ ω, ∑' k, M.P (ω 0) {k} * v k ∂pathMeasure M f.toPolicy i) = _
            rw [← lintegral_map (f := fun p : ℕ × A => ∑' k, M.P p {k} * v k)
              (hsumMeas v) (measurable_pi_apply 0), hmarg0]
            simp only [initMeasure, StationaryPolicy.toPolicy, Kernel.deterministic_apply]
            rw [Measure.map_dirac (f.1 i)]
            simp only [lintegral_dirac]
            by_cases hj : j = 0
            · subst j
              simp [v]
            · rw [if_neg hj, tsum_eq_single j]
              · simp [v, hj]
              · intro k hk
                simp [v, hk]
          have hsupport (π : Policy M) (i : ℕ) (S : Set (ℕ × A))
              (hS : MeasurableSet S) (h0 : initMeasure π i Sᶜ = 0)
              (hs : ∀ t hist, stepKernel M π t hist Sᶜ = 0) (t : ℕ) :
              ∀ᵐ ω ∂pathMeasure M π i, ω t ∈ S := by
            rw [ae_iff]
            change (pathMeasure M π i) ((fun ω => ω t) ⁻¹' Sᶜ) = 0
            cases t with
            | zero =>
              rw [← Measure.map_apply (measurable_pi_apply 0) hS.compl, hmarg0]
              exact h0
            | succ t =>
              rw [← lintegral_indicator_one (hS.compl.preimage (measurable_pi_apply (t + 1)))]
              have hh := hstep π i t (Sᶜ.indicator (1 : (ℕ × A) → ℝ≥0∞))
                (measurable_one.indicator hS.compl)
              simp_rw [lintegral_indicator_one hS.compl, hs, lintegral_zero] at hh
              simpa only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply] using hh
          have hSadm : MeasurableSet {p : ℕ × A | p.2 ∈ M.U p.1} := by
            have he : {p : ℕ × A | p.2 ∈ M.U p.1} = ⋃ i, ({i} ×ˢ M.U i) := by
              ext p
              simp
            rw [he]
            exact MeasurableSet.iUnion (fun i =>
              (measurableSet_singleton i).prod (M.U_compact i).isClosed.measurableSet)
          have hadm (π : Policy M) (i t : ℕ) :
              ∀ᵐ ω ∂pathMeasure M π i, (ω t).2 ∈ M.U (ω t).1 := by
            apply hsupport π i _ hSadm
            · unfold initMeasure
              rw [Measure.map_apply (show Measurable (fun a : A => (i, a)) from
                measurable_const.prodMk measurable_id) hSadm.compl]
              exact π.adm 0 (fun j => j.elim0, i)
            · intro n hist
              unfold stepKernel
              erw [Kernel.compProd_apply hSadm.compl]
              simp only [Kernel.comap_apply]
              change (∫⁻ j, π.rule (n + 1) (histFin n hist, j) (M.U j)ᶜ
                ∂M.P (lastPair n hist)) = 0
              simp only [π.adm, lintegral_zero]
          have hSgraph (f : StationaryPolicy M) :
              MeasurableSet {p : ℕ × A | p.2 = f.1 p.1} := by
            have he : {p : ℕ × A | p.2 = f.1 p.1} = ⋃ i, ({i} ×ˢ {f.1 i}) := by
              ext ⟨i, a⟩
              simp [eq_comm]
            rw [he]
            exact MeasurableSet.iUnion (fun i =>
              (measurableSet_singleton i).prod (measurableSet_singleton (f.1 i)))
          have hact (f : StationaryPolicy M) (i t : ℕ) :
              ∀ᵐ ω ∂pathMeasure M f.toPolicy i, (ω t).2 = f.1 (ω t).1 := by
            apply hsupport f.toPolicy i _ (hSgraph f)
            · simp [initMeasure, StationaryPolicy.toPolicy, Kernel.deterministic_apply,
                Measure.map_dirac]
            · intro n hist
              unfold stepKernel
              erw [Kernel.compProd_apply (hSgraph f).compl]
              simp only [Kernel.comap_apply, StationaryPolicy.toPolicy, Kernel.deterministic_apply]
              have hz (j : ℕ) : (Measure.dirac (f.1 j))
                  ((fun a : A => (j, a)) ⁻¹' {p : ℕ × A | p.2 = f.1 p.1}ᶜ) = 0 := by
                rw [Measure.dirac_apply' _ ((hSgraph f).compl.preimage measurable_prodMk_left)]
                simp
              simp only [hz, lintegral_zero]
          let W : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (w i)
          let C : ℕ → A → ℝ≥0∞ := fun i a => ENNReal.ofReal (M.c i a)
          let Q : ℕ → A → (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun i a v =>
            ∑' j, if j = 0 then 0 else M.P (i, a) {j} * v j
          have hD (i : ℕ) (a : A) (ha : a ∈ M.U i) : C i a + 1 + Q i a W ≤ W i := by
            let f : StationaryPolicy M := ⟨fun j => if j = i then a else
                Classical.choose (M.U_nonempty j), by
              intro j
              dsimp only
              split_ifs with hj
              · simpa [hj] using ha
              · exact Classical.choose_spec (M.U_nonempty j)⟩
            have hh := hdrift f i
            simpa [hkill1, f, C, Q, W, ite_mul] using hh
          have hW (i : ℕ) : 1 ≤ W i := by
            let a := Classical.choose (M.U_nonempty i)
            exact le_trans ((le_add_of_nonneg_left (zero_le (a := C i a))).trans
              (le_add_of_nonneg_right (zero_le (a := Q i a W))))
              (hD i a (Classical.choose_spec (M.U_nonempty i)))
          have hw1 (i : ℕ) : 1 ≤ w i := by
            have hh := hW i
            exact (ENNReal.ofReal_le_ofReal_iff (hw i)).mp (by simpa [W] using hh)
          have hPsum (i : ℕ) (a : A) : (∑' j, M.P (i, a) {j}) = 1 := by
            have hh : (∫⁻ j, (1 : ℝ≥0∞) ∂M.P (i, a)) = 1 := by simp
            simpa only [lintegral_countable', one_mul] using hh
          have hsplit (i : ℕ) (a : A) (v : ℕ → ℝ≥0∞) :
              (∑' j, M.P (i, a) {j} * v j) = M.P (i, a) {0} * v 0 + Q i a v := by
            dsimp only [Q]
            conv_lhs => rw [ENNReal.tsum_eq_add_tsum_ite (f := fun j => M.P (i, a) {j} * v j) 0]
            congr 1
            apply tsum_congr
            intro j
            by_cases hj : j = 0 <;> simp [hj]
          have hlin (i : ℕ) (a : A) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) :
              (∑' j, M.P (i, a) {j} * (v j + k)) =
                (∑' j, M.P (i, a) {j} * v j) + k := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hPsum, one_mul]
          have hp0 (i : ℕ) (a : A) : M.P (i, a) {0} ≤ 1 := by
            exact prob_le_one
          have hCW (i : ℕ) (a : A) (ha : a ∈ M.U i) :
              C i a + (∑' j, M.P (i, a) {j} * W j) ≤ W i + W 0 := by
            rw [hsplit]
            calc
              C i a + (M.P (i, a) {0} * W 0 + Q i a W) =
                (C i a + Q i a W) + M.P (i, a) {0} * W 0 := by ac_rfl
              _ ≤ W i + 1 * W 0 := add_le_add
                ((show C i a + Q i a W ≤ C i a + 1 + Q i a W from
                  calc
                    _ ≤ C i a + Q i a W + 1 := le_add_of_nonneg_right zero_le
                    _ = _ := by ac_rfl).trans (hD i a ha))
                (by gcongr; exact hp0 i a)
              _ = _ := by rw [one_mul]
          let T (b : ℝ≥0∞) : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞) :=
            { toFun := fun v i => ⨅ a : M.U i,
                C i a + b * ∑' j, M.P (i, a) {j} * v j
              monotone' := by
                intro v u hv i
                apply iInf_mono
                intro a
                gcongr with j
                exact hv j }
          let V (b : ℝ≥0∞) : ℕ → ℝ≥0∞ := (T b).lfp
          have hBell (b : ℝ≥0∞) (i : ℕ) :
              V b i = ⨅ a : M.U i, C i a + b * ∑' j, M.P (i, a) {j} * V b j := by
            exact (congrFun (T b).map_lfp i).symm
          have hVbound (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) :
              V b i ≤ W i + W 0 / (1 - b) := by
            have hd : 1 - b ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hb)
            have hdtop : 1 - b ≠ ∞ := ENNReal.sub_ne_top (by simp)
            have hk : W 0 + b * (W 0 / (1 - b)) = W 0 / (1 - b) := by
              calc
                W 0 + b * (W 0 / (1 - b)) =
                    (1 - b) * (W 0 / (1 - b)) + b * (W 0 / (1 - b)) := by
                      rw [ENNReal.mul_div_cancel hd hdtop]
                _ = ((1 - b) + b) * (W 0 / (1 - b)) := by rw [add_mul]
                _ = _ := by rw [tsub_add_cancel_of_le hb.le, one_mul]
            have hh : T b (fun i => W i + W 0 / (1 - b)) ≤
                (fun i => W i + W 0 / (1 - b)) := by
              intro k
              obtain ⟨a, ha⟩ := M.U_nonempty k
              refine (iInf_le (fun a : M.U k => C k a + b *
                ∑' j, M.P (k, a) {j} * (W j + W 0 / (1 - b))) ⟨a, ha⟩).trans ?_
              rw [hlin, mul_add]
              calc
                C k a + (b * (∑' j, M.P (k, a) {j} * W j) + b * (W 0 / (1 - b)))
                    ≤ (C k a + ∑' j, M.P (k, a) {j} * W j) + b * (W 0 / (1 - b)) := by
                      rw [← add_assoc]
                      gcongr
                      exact mul_le_of_le_one_left' hb.le
                _ ≤ (W k + W 0) + b * (W 0 / (1 - b)) :=
                  add_le_add (hCW k a ha) le_rfl
                _ = _ := by rw [add_assoc, hk]
            exact (T b).lfp_le hh i
          have hVfinite (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) : V b i ≠ ∞ := by
            apply ne_top_of_le_ne_top _ (hVbound b hb i)
            exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
              ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt (tsub_pos_iff_lt.mpr hb))⟩
          have hPc (i j : ℕ) : ContinuousOn (fun a => M.P (i, a) {j}) (M.U i) := by
            apply (ENNReal.continuous_ofReal.comp_continuousOn (M.P_cont i j)).congr
            intro a ha
            exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          have hmin (b : ℝ≥0∞) (hb : b < 1) (v : ℕ → ℝ≥0∞)
              (hv : ∀ j, v j ≠ ∞) (i : ℕ) :
              ∃ a : M.U i, (⨅ a : M.U i, C i a + b * ∑' j, M.P (i, a) {j} * v j) =
                C i a + b * ∑' j, M.P (i, a) {j} * v j := by
            have hf : LowerSemicontinuousOn
                (fun a => C i a + b * ∑' j, M.P (i, a) {j} * v j) (M.U i) := by
              simp_rw [← ENNReal.tsum_mul_left]
              apply (ENNReal.continuous_ofReal.comp_continuousOn (M.c_cont i)).lowerSemicontinuousOn.add
              apply lowerSemicontinuousOn_tsum
              intro j
              exact ((ENNReal.continuous_const_mul (ne_top_of_lt (hb.trans ENNReal.one_lt_top))).comp_continuousOn
                ((ENNReal.continuous_mul_const (hv j)).comp_continuousOn (hPc i j))).lowerSemicontinuousOn
            obtain ⟨a, ha, hma⟩ := hf.exists_isMinOn (M.U_nonempty i) (M.U_compact i)
            refine ⟨⟨a, ha⟩, ?_⟩
            apply le_antisymm
            · exact iInf_le _ (⟨a, ha⟩ : M.U i)
            · exact le_iInf (fun x => hma x.2)
          have hchoice (b : ℝ≥0∞) (hb : b < 1) : ∃ f : StationaryPolicy M,
              ∀ i, V b i = C i (f.1 i) + b * ∑' j, M.P (i, f.1 i) {j} * V b j := by
            choose a ha using hmin b hb (V b) (hVfinite b hb)
            refine ⟨⟨fun i => (a i).1, fun i => (a i).2⟩, ?_⟩
            intro i
            rw [hBell]
            exact ha i
          have hstart (π : Policy M) (i : ℕ) (v : ℕ → ℝ≥0∞) :
              (∫⁻ ω, v (ω 0).1 ∂pathMeasure M π i) = v i := by
            rw [← lintegral_map (f := fun p : ℕ × A => v p.1)
              ((measurable_from_top (f := v)).comp measurable_fst) (measurable_pi_apply 0), hmarg0]
            unfold initMeasure
            rw [lintegral_map (f := fun p : ℕ × A => v p.1)
              ((measurable_from_top (f := v)).comp measurable_fst)
              (show Measurable (fun a : A => (i, a)) from measurable_const.prodMk measurable_id)]
            simp
          have hstateE (π : Policy M) (i n : ℕ) (v : ℕ → ℝ≥0∞) :
              (∫⁻ ω, v (ω (n + 1)).1 ∂pathMeasure M π i) =
                ∫⁻ ω, ∑' j, M.P (ω n) {j} * v j ∂pathMeasure M π i := by
            rw [hstep π i n (fun p : ℕ × A => v p.1)
              ((measurable_from_top (f := v)).comp measurable_fst)]
            simp_rw [hstate]
            rfl
          let E (n : ℕ) : Set (ℕ → ℕ × A) :=
            {ω | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ≠ 0}
          have hE (n : ℕ) : MeasurableSet (E n) := by
            have he : E n = ⋂ t : ℕ, ⋂ (_ : 1 ≤ t), ⋂ (_ : t ≤ n),
                {ω : ℕ → ℕ × A | (ω t).1 ≠ 0} := by
              ext ω
              simp only [E, Set.mem_setOf_eq, Set.mem_iInter]
            rw [he]
            apply MeasurableSet.iInter
            intro t
            apply MeasurableSet.iInter
            intro ht
            apply MeasurableSet.iInter
            intro htn
            exact ((measurableSet_singleton (0 : ℕ)).preimage
              (show Measurable (fun ω : ℕ → ℕ × A => (ω t).1) from
                measurable_fst.comp (measurable_pi_apply t))).compl
          let K (f : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
            ∑' j, killedPow M f n i j * v j
          have hKI (f : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) :
              K f n i v = ∫⁻ ω, (E n).indicator (fun ω => v (ω n).1) ω
                ∂pathMeasure M f.toPolicy i := by
            calc
              K f n i v = ∫⁻ j, v j
                  ∂(((pathMeasure M f.toPolicy i).restrict (E n)).map (fun ω => (ω n).1)) := by
                rw [lintegral_countable']
                dsimp only [K, killedPow]
                apply tsum_congr
                intro j
                rw [Measure.map_apply (f := fun ω : ℕ → ℕ × A => (ω n).1)
                  (measurable_fst.comp (measurable_pi_apply n))
                  (measurableSet_singleton j), Measure.restrict_apply
                  (show MeasurableSet ((fun ω : ℕ → ℕ × A => (ω n).1) ⁻¹' {j}) from
                    (measurableSet_singleton j).preimage (measurable_fst.comp (measurable_pi_apply n)))]
                rw [mul_comm]
                congr 1
                apply congrArg (pathMeasure M f.toPolicy i)
                ext ω
                simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.mem_setOf_eq, and_comm]
              _ = _ := by
                rw [lintegral_map (g := fun ω : ℕ → ℕ × A => (ω n).1)
                  (measurable_from_top (f := v))
                  (measurable_fst.comp (measurable_pi_apply n)), lintegral_indicator (hE n)]
          have hKzero (f : StationaryPolicy M) (i : ℕ) (v : ℕ → ℝ≥0∞) :
              K f 0 i v = v i := by
            rw [hKI]
            have he : E 0 = Set.univ := by
              ext ω
              simp only [E, Set.mem_setOf_eq, Set.mem_univ, iff_true]
              intro t ht ht'
              omega
            rw [he]
            simpa only [Set.indicator_univ] using hstart f.toPolicy i v
          have hEsucc (n : ℕ) (ω : ℕ → ℕ × A) :
              ω ∈ E (n + 1) ↔ ω ∈ E n ∧ (ω (n + 1)).1 ≠ 0 := by
            constructor
            · intro h
              exact ⟨fun t ht ht' => h t ht (Nat.le_succ_of_le ht'),
                h (n + 1) (by omega) le_rfl⟩
            · rintro ⟨h, hn⟩ t ht ht'
              by_cases htn : t ≤ n
              · exact h t ht htn
              · have he : t = n + 1 := by omega
                simpa only [he] using hn
          have hKsucc (f : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) :
              K f (n + 1) i v = K f n i (fun k => Q k (f.1 k) v) := by
            let B : Set ((j : Finset.Iic n) → ℕ × A) :=
              {hist | ∀ t, ∀ _ : 1 ≤ t, ∀ ht : t ≤ n,
                (hist ⟨t, Finset.mem_Iic.mpr ht⟩).1 ≠ 0}
            have hB : MeasurableSet B := by
              have he : B = ⋂ t : ℕ, ⋂ (_ : 1 ≤ t), ⋂ (ht : t ≤ n),
                  {hist : (j : Finset.Iic n) → ℕ × A |
                    (hist ⟨t, Finset.mem_Iic.mpr ht⟩).1 ≠ 0} := by
                ext hist
                simp only [B, Set.mem_setOf_eq, Set.mem_iInter]
              rw [he]
              apply MeasurableSet.iInter
              intro t
              apply MeasurableSet.iInter
              intro ht
              apply MeasurableSet.iInter
              intro htn
              exact ((measurableSet_singleton (0 : ℕ)).preimage
                (show Measurable (fun hist : (j : Finset.Iic n) → ℕ × A =>
                  (hist ⟨t, Finset.mem_Iic.mpr htn⟩).1) from
                  measurable_fst.comp (measurable_pi_apply _))).compl
            let v0 : ℕ → ℝ≥0∞ := fun j => if j = 0 then 0 else v j
            let G : ((j : Finset.Iic n) → ℕ × A) × (ℕ × A) → ℝ≥0∞ :=
              (Prod.fst ⁻¹' B).indicator (fun p => v0 p.2.1)
            have hG : Measurable G :=
              ((measurable_from_top (f := v0)).comp (measurable_fst.comp measurable_snd)).indicator
                (hB.preimage measurable_fst)
            have hinner (hist : (j : Finset.Iic n) → ℕ × A) :
                (∫⁻ y, G (hist, y) ∂stepKernel M f.toPolicy n hist) =
                if hist ∈ B then Q (lastPair n hist).1 (lastPair n hist).2 v else 0 := by
              by_cases hh : hist ∈ B
              · simp only [G, Set.indicator_apply, Set.mem_preimage, if_pos hh]
                rw [hstate]
                dsimp only [Q]
                apply tsum_congr
                intro j
                by_cases hj : j = 0 <;> simp [v0, hj]
              · simp [G, hh]
            calc
              K f (n + 1) i v = ∫⁻ ω,
                  G (Preorder.frestrictLe n ω, ω (n + 1)) ∂pathMeasure M f.toPolicy i := by
                rw [hKI]
                apply lintegral_congr
                intro ω
                have he : Preorder.frestrictLe n ω ∈ B ↔ ω ∈ E n := Iff.rfl
                by_cases hn : ω ∈ E n <;> by_cases hz : (ω (n + 1)).1 = 0 <;>
                  simp [G, v0, Set.indicator_apply, Set.mem_preimage, he, hEsucc, hn, hz]
              _ = ∫⁻ ω, ∫⁻ y, G (Preorder.frestrictLe n ω, y)
                  ∂stepKernel M f.toPolicy n (Preorder.frestrictLe n ω)
                  ∂pathMeasure M f.toPolicy i := hjoint f.toPolicy i n G hG
              _ = K f n i (fun k => Q k (f.1 k) v) := by
                simp_rw [hinner]
                rw [hKI]
                apply lintegral_congr_ae
                filter_upwards [hact f i n] with ω ha
                have he : Preorder.frestrictLe n ω ∈ B ↔ ω ∈ E n := Iff.rfl
                simp only [he, lastPair, Preorder.frestrictLe_apply]
                rw [ha]
                simp only [Set.indicator_apply]
          have hKmono (f : StationaryPolicy M) (n i : ℕ) {v u : ℕ → ℝ≥0∞}
              (hvu : ∀ j, v j ≤ u j) : K f n i v ≤ K f n i u := by
            apply ENNReal.tsum_le_tsum
            intro j
            gcongr
            exact hvu j
          have hKscale (f : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) :
              K f n i (fun j => k * v j) = k * K f n i v := by
            dsimp only [K]
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro j
            ac_rfl
          have hmax (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) (hk : k ≠ ∞)
              (hv : ∀ i, v i ≤ k * W i) (hsub : ∀ i, v i ≤ Q i (f.1 i) v) : ∀ i, v i = 0 := by
            have hn (n i : ℕ) : v i ≤ K f n i v := by
              induction n with
              | zero => rw [hKzero]
              | succ n ih => exact ih.trans ((hKmono f n i hsub).trans_eq (hKsucc f n i v).symm)
            intro i
            apply le_antisymm _ bot_le
            have ht : Tendsto (fun n => k * K f n i W) atTop (𝓝 0) := by
              simpa only [K, W, mul_zero, Function.comp_def] using
                (ENNReal.continuous_const_mul hk).continuousAt.tendsto.comp (hkill f i)
            exact ge_of_tendsto ht (Filter.Eventually.of_forall (fun n =>
              (hn n i).trans ((hKmono f n i hv).trans_eq (hKscale f n i W k))))
          have hQmono (i : ℕ) (a : A) {v u : ℕ → ℝ≥0∞} (hvu : ∀ j, v j ≤ u j) :
              Q i a v ≤ Q i a u := by
            apply ENNReal.tsum_le_tsum
            intro j
            split_ifs
            · exact le_rfl
            · exact mul_le_mul' le_rfl (hvu j)
          have hQadd (i : ℕ) (a : A) (v u : ℕ → ℝ≥0∞) :
              Q i a (fun j => v j + u j) = Q i a v + Q i a u := by
            dsimp only [Q]
            rw [← ENNReal.tsum_add]
            apply tsum_congr
            intro j
            by_cases hj : j = 0 <;> simp [hj, mul_add]
          have hQscale (i : ℕ) (a : A) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) :
              Q i a (fun j => k * v j) = k * Q i a v := by
            dsimp only [Q]
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro j
            by_cases hj : j = 0
            · simp [hj]
            · simp only [if_neg hj]
              ac_rfl
          have hQconst (i : ℕ) (a : A) (k : ℝ≥0∞) :
              M.P (i, a) {0} * k + Q i a (fun _ => k) = k := by
            rw [← hsplit i a (fun _ => k), ENNReal.tsum_mul_right, hPsum, one_mul]
          have hCQ (i : ℕ) (a : A) (ha : a ∈ M.U i) : C i a + Q i a W ≤ W i := by
            apply le_trans _ (hD i a ha)
            calc
              _ ≤ C i a + Q i a W + 1 := le_add_of_nonneg_right zero_le
              _ = _ := by ac_rfl
          have h1Q (i : ℕ) (a : A) (ha : a ∈ M.U i) : 1 + Q i a W ≤ W i := by
            exact (le_add_of_nonneg_left (a := 1 + Q i a W) (b := C i a) zero_le).trans
              (by simpa only [add_assoc] using hD i a ha)
          have hupper (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) : V b i ≤ V b 0 + W i := by
            let d : ℕ → ℝ≥0∞ := fun j => V b j - (V b 0 + W j)
            let k := W 0 / (1 - b)
            let f : StationaryPolicy M := Classical.choice hex
            have hk : k ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
              (ne_of_gt (tsub_pos_iff_lt.mpr hb))
            have hd (j : ℕ) : d j ≤ (1 + k) * W j := by
              calc
                d j ≤ V b j := tsub_le_self
                _ ≤ W j + k := hVbound b hb j
                _ ≤ W j + k * W j := add_le_add le_rfl (by
                  simpa only [mul_one] using mul_le_mul' (le_refl k) (hW j))
                _ = _ := by rw [add_mul, one_mul]
            have hs (j : ℕ) : d j ≤ Q j (f.1 j) d := by
              have hp : (∑' l, M.P (j, f.1 j) {l} * V b l) ≤
                  V b 0 + Q j (f.1 j) W + Q j (f.1 j) d := by
                rw [hsplit]
                calc
                  _ ≤ M.P (j, f.1 j) {0} * V b 0 +
                      Q j (f.1 j) (fun l => (V b 0 + W l) + d l) :=
                    add_le_add le_rfl (hQmono j (f.1 j) (fun l => le_add_tsub))
                  _ = _ := by
                    rw [hQadd, hQadd, ← add_assoc, ← add_assoc, hQconst]
              apply tsub_le_iff_left.mpr
              have hvi : V b j ≤ C j (f.1 j) + b * ∑' l, M.P (j, f.1 j) {l} * V b l := by
                rw [hBell]
                exact iInf_le _ (⟨f.1 j, f.2 j⟩ : M.U j)
              calc
                V b j ≤ C j (f.1 j) + b * ∑' l, M.P (j, f.1 j) {l} * V b l := hvi
                _ ≤ C j (f.1 j) + ∑' l, M.P (j, f.1 j) {l} * V b l :=
                  add_le_add le_rfl (mul_le_of_le_one_left' hb.le)
                _ ≤ C j (f.1 j) + (V b 0 + Q j (f.1 j) W + Q j (f.1 j) d) :=
                  add_le_add le_rfl hp
                _ = (V b 0 + (C j (f.1 j) + Q j (f.1 j) W)) + Q j (f.1 j) d := by ac_rfl
                _ ≤ _ := add_le_add (add_le_add le_rfl (hCQ j (f.1 j) (f.2 j))) le_rfl
            have hz := hmax f d (1 + k) (ENNReal.add_ne_top.mpr ⟨by simp, hk⟩) hd hs i
            exact tsub_eq_zero_iff_le.mp hz
          have hlower (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) :
              V b 0 ≤ V b i + ((1 - b) * V b 0) * W i := by
            obtain ⟨f, hf⟩ := hchoice b hb
            let r := (1 - b) * V b 0
            let d : ℕ → ℝ≥0∞ := fun j => V b 0 - (V b j + r * W j)
            have hr : r + b * V b 0 = V b 0 := by
              dsimp only [r]
              rw [← add_mul, tsub_add_cancel_of_le hb.le, one_mul]
            have hd (j : ℕ) : d j ≤ V b 0 * W j := by
              exact (tsub_le_self : d j ≤ V b 0).trans
                (by simpa only [mul_one] using mul_le_mul' (le_refl (V b 0)) (hW j))
            have hs (j : ℕ) : d j ≤ Q j (f.1 j) d := by
              have hp : V b 0 ≤ (∑' l, M.P (j, f.1 j) {l} * V b l) +
                  r * Q j (f.1 j) W + Q j (f.1 j) d := by
                calc
                  V b 0 = M.P (j, f.1 j) {0} * V b 0 + Q j (f.1 j) (fun _ => V b 0) :=
                    (hQconst j (f.1 j) (V b 0)).symm
                  _ ≤ M.P (j, f.1 j) {0} * V b 0 +
                      Q j (f.1 j) (fun l => (V b l + r * W l) + d l) :=
                    add_le_add le_rfl (hQmono j (f.1 j) (fun l => le_add_tsub))
                  _ = _ := by rw [hQadd, hQadd, hQscale, ← add_assoc, ← add_assoc, ← hsplit]
              apply tsub_le_iff_left.mpr
              calc
                V b 0 = r + b * V b 0 := hr.symm
                _ ≤ r + b * ((∑' l, M.P (j, f.1 j) {l} * V b l) +
                    r * Q j (f.1 j) W + Q j (f.1 j) d) :=
                  add_le_add le_rfl (mul_le_mul' le_rfl hp)
                _ = r + ((b * (∑' l, M.P (j, f.1 j) {l} * V b l) +
                    b * (r * Q j (f.1 j) W)) + b * Q j (f.1 j) d) := by rw [mul_add, mul_add]
                _ ≤ r + ((V b j + r * Q j (f.1 j) W) + Q j (f.1 j) d) := by
                  apply add_le_add le_rfl
                  apply add_le_add
                  · apply add_le_add
                    · rw [hf j]
                      exact le_add_of_nonneg_left zero_le
                    · exact mul_le_of_le_one_left' hb.le
                  · exact mul_le_of_le_one_left' hb.le
                _ = V b j + r * (1 + Q j (f.1 j) W) + Q j (f.1 j) d := by
                  rw [mul_add, mul_one]
                  ac_rfl
                _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (h1Q j (f.1 j) (f.2 j)))) le_rfl
            have hz := hmax f d (V b 0) (hVfinite b hb 0) hd hs i
            exact tsub_eq_zero_iff_le.mp hz
          have hPadd (i : ℕ) (a : A) (v u : ℕ → ℝ≥0∞) :
              (∑' j, M.P (i, a) {j} * (v j + u j)) =
                (∑' j, M.P (i, a) {j} * v j) + ∑' j, M.P (i, a) {j} * u j := by
            simp_rw [mul_add]
            exact ENNReal.tsum_add
          have hPscale (i : ℕ) (a : A) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) :
              (∑' j, M.P (i, a) {j} * (k * v j)) = k * ∑' j, M.P (i, a) {j} * v j := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro j
            ac_rfl
          have hPWfinite (i : ℕ) (a : A) (ha : a ∈ M.U i) :
              (∑' j, M.P (i, a) {j} * W j) ≠ ∞ := by
            apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
            exact (le_add_of_nonneg_left zero_le).trans (hCW i a ha)
          let R : ℝ≥0∞ := 2 * W 0
          have hR : R ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
          let r (b : ℝ≥0∞) := (1 - b) * V b 0
          have hrbound (b : ℝ≥0∞) (hb : b < 1) : r b ≤ R := by
            have hd : 1 - b ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hb)
            have hdtop : 1 - b ≠ ∞ := ENNReal.sub_ne_top (by simp)
            calc
              r b ≤ (1 - b) * (W 0 + W 0 / (1 - b)) :=
                mul_le_mul' le_rfl (hVbound b hb 0)
              _ = (1 - b) * W 0 + W 0 := by rw [mul_add, ENNReal.mul_div_cancel hd hdtop]
              _ ≤ W 0 + W 0 := add_le_add (mul_le_of_le_one_left' tsub_le_self) le_rfl
              _ = _ := by simp only [R, two_mul]
          let U (b : ℝ≥0∞) (i : ℕ) := V b i + R * W i - V b 0
          have hUeq (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) :
              U b i + V b 0 = V b i + R * W i := by
            apply tsub_add_cancel_of_le
            exact (hlower b hb i).trans (add_le_add le_rfl (mul_le_mul' (hrbound b hb) le_rfl))
          have hUbound (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) : U b i ≤ (R + 1) * W i := by
            apply tsub_le_iff_left.mpr
            calc
              V b i + R * W i ≤ (V b 0 + W i) + R * W i := add_le_add (hupper b hb i) le_rfl
              _ = _ := by rw [add_mul, one_mul]; ac_rfl
          have hUfinite (b : ℝ≥0∞) (hb : b < 1) (i : ℕ) : U b i ≠ ∞ := by
            exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
              (ENNReal.add_ne_top.mpr ⟨hR, by simp⟩) ENNReal.ofReal_ne_top) (hUbound b hb i)
          have hEq (b : ℝ≥0∞) (hb : b < 1) (f : StationaryPolicy M)
              (hf : ∀ i, V b i = C i (f.1 i) + b * ∑' j, M.P (i, f.1 i) {j} * V b j) (i : ℕ) :
              C i (f.1 i) + b * (∑' j, M.P (i, f.1 i) {j} * U b j) + R * W i =
                r b + U b i + b * (R * ∑' j, M.P (i, f.1 i) {j} * W j) := by
            have hpu : (∑' j, M.P (i, f.1 i) {j} * U b j) + V b 0 =
                (∑' j, M.P (i, f.1 i) {j} * V b j) + R * ∑' j, M.P (i, f.1 i) {j} * W j := by
              rw [← hlin]
              simp_rw [hUeq b hb]
              rw [hPadd, hPscale]
            have hrv : r b + b * V b 0 = V b 0 := by
              dsimp only [r]
              rw [← add_mul, tsub_add_cancel_of_le hb.le, one_mul]
            apply (ENNReal.add_left_inj (ENNReal.mul_ne_top
              (ne_top_of_lt (hb.trans ENNReal.one_lt_top)) (hVfinite b hb 0))).mp
            change _ + b * V b 0 = _ + b * V b 0
            calc
              (C i (f.1 i) + b * (∑' j, M.P (i, f.1 i) {j} * U b j) + R * W i) + b * V b 0 =
                  C i (f.1 i) + b * ((∑' j, M.P (i, f.1 i) {j} * U b j) + V b 0) + R * W i := by
                    rw [mul_add]; ac_rfl
              _ = V b i + b * (R * ∑' j, M.P (i, f.1 i) {j} * W j) + R * W i := by
                rw [hpu, mul_add, ← add_assoc, ← hf i]
              _ = (r b + U b i + b * (R * ∑' j, M.P (i, f.1 i) {j} * W j)) + b * V b 0 := by
                calc
                  _ = (U b i + V b 0) + b * (R * ∑' j, M.P (i, f.1 i) {j} * W j) := by
                    rw [hUeq b hb]; ac_rfl
                  _ = _ := by
                    conv_lhs => rw [← hrv]
                    ac_rfl
          have hprob (π : Policy M) (i : ℕ) : IsProbabilityMeasure (pathMeasure M π i) := by
            haveI := hinit π i
            unfold pathMeasure
            infer_instance
          let F (π : Policy M) (i n : ℕ) (v : ℕ → ℝ≥0∞) :=
            ∫⁻ ω, v (ω n).1 ∂pathMeasure M π i
          have hFbound (π : Policy M) (i n : ℕ) : F π i n W ≤ W i + n * W 0 := by
            haveI := hprob π i
            induction n with
            | zero => simp only [F, hstart, Nat.cast_zero, zero_mul, add_zero, le_refl]
            | succ n ih =>
              calc
                F π i (n + 1) W = ∫⁻ ω, ∑' j, M.P (ω n) {j} * W j ∂pathMeasure M π i := hstateE π i n W
                _ ≤ ∫⁻ ω, W (ω n).1 + W 0 ∂pathMeasure M π i := by
                  apply lintegral_mono_ae
                  filter_upwards [hadm π i n] with ω ha
                  exact (le_add_of_nonneg_left zero_le).trans (hCW _ _ ha)
                _ = F π i n W + W 0 := by
                  rw [lintegral_add_left (show Measurable (fun ω : ℕ → ℕ × A => W (ω n).1) from
                    (measurable_from_top (f := W)).comp (measurable_fst.comp (measurable_pi_apply n)))]
                  simp [F]
                _ ≤ (W i + n * W 0) + W 0 := add_le_add ih le_rfl
                _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
          have hFfinite (π : Policy M) (i n : ℕ) : F π i n W ≠ ∞ := by
            apply ne_top_of_le_ne_top _ (hFbound π i n)
            finiteness
          let b (n : ℕ) : ℝ≥0∞ := 1 - (n + 2 : ℝ≥0∞)⁻¹
          have hb (n : ℕ) : b n < 1 := by
            apply ENNReal.sub_lt_self (by simp) (by simp)
            simp
          have hbt : Tendsto b atTop (𝓝 1) := by
            have ht : Tendsto (fun n : ℕ => (n + 2 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
              simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
                ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
            simpa only [Function.comp_def, tsub_zero] using
              (ENNReal.tendsto_sub (a := (1 : ℝ≥0∞)) (b := 0) (Or.inl (by simp))).comp (tendsto_const_nhds.prodMk_nhds ht)
          choose fs hfs using fun n => hchoice (b n) (hb n)
          letI (i : ℕ) : CompactSpace (M.U i) := isCompact_iff_compactSpace.mp (M.U_compact i)
          let X := (∀ i, M.U i) × (ℝ≥0∞ × (ℕ → ℝ≥0∞))
          let seq (n : ℕ) : X := (fun i => ⟨(fs n).1 i, (fs n).2 i⟩, r (b n), U (b n))
          obtain ⟨x, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq seq
          let f : StationaryPolicy M := ⟨fun i => (x.1 i).1, fun i => (x.1 i).2⟩
          let ρ : ℝ≥0∞ := x.2.1
          let u : ℕ → ℝ≥0∞ := x.2.2
          have hft : PolicyTendsto M (fun n => fs (φ n)) f := by
            intro i
            exact (continuous_subtype_val.tendsto _).comp
              ((continuous_apply i).tendsto _ |>.comp ((continuous_fst.tendsto _).comp ht))
          have hrt : Tendsto (fun n => r (b (φ n))) atTop (𝓝 ρ) :=
            (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp ht)
          have hut (i : ℕ) : Tendsto (fun n => U (b (φ n)) i) atTop (𝓝 (u i)) :=
            (continuous_apply i).tendsto _ |>.comp ((continuous_snd.tendsto _).comp
              ((continuous_snd.tendsto _).comp ht))
          have hρ : ρ ≤ R := le_of_tendsto hrt (Eventually.of_forall (fun n => hrbound _ (hb _)))
          have hu (i : ℕ) : u i ≤ (R + 1) * W i :=
            le_of_tendsto (hut i) (Eventually.of_forall (fun n => hUbound _ (hb _) i))
          have hρfin : ρ ≠ ∞ := ne_top_of_le_ne_top hR hρ
          have hufin (i : ℕ) : u i ≠ ∞ := ne_top_of_le_ne_top
            (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hR, by simp⟩) ENNReal.ofReal_ne_top) (hu i)
          have hct (i : ℕ) : Tendsto (fun n => C i ((fs (φ n)).1 i)) atTop (𝓝 (C i (f.1 i))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp
              ((show Tendsto (M.c i) (𝓝[M.U i] (f.1 i)) (𝓝 (M.c i (f.1 i))) from M.c_cont i (f.1 i) (f.2 i)).comp
                (tendsto_nhdsWithin_iff.mpr ⟨hft i, Eventually.of_forall (fun n => (fs (φ n)).2 i)⟩))
          have hpt (i j : ℕ) : Tendsto (fun n => M.P (i, (fs (φ n)).1 i) {j}) atTop
              (𝓝 (M.P (i, f.1 i) {j})) :=
            (show Tendsto (fun a => M.P (i, a) {j}) (𝓝[M.U i] (f.1 i)) (𝓝 (M.P (i, f.1 i) {j})) from hPc i j (f.1 i) (f.2 i)).comp
              (tendsto_nhdsWithin_iff.mpr ⟨hft i, Eventually.of_forall (fun n => (fs (φ n)).2 i)⟩)
          have hlim (i : ℕ) :
              C i (f.1 i) + (∑' j, M.P (i, f.1 i) {j} * u j) + R * W i ≤
                ρ + u i + R * ∑' j, M.P (i, f.1 i) {j} * W j := by
            have hfin (s : Finset ℕ) :
                C i (f.1 i) + (∑ j ∈ s, M.P (i, f.1 i) {j} * u j) + R * W i ≤
                  ρ + u i + R * ∑' j, M.P (i, f.1 i) {j} * W j := by
              have hst : Tendsto (fun n => ∑ j ∈ s,
                  M.P (i, (fs (φ n)).1 i) {j} * U (b (φ n)) j) atTop
                  (𝓝 (∑ j ∈ s, M.P (i, f.1 i) {j} * u j)) := by
                apply tendsto_finset_sum
                intro j hj
                exact ENNReal.Tendsto.mul (hpt i j) (Or.inr (hufin j)) (hut j)
                  (Or.inr (measure_ne_top _ _))
              have hleft := ((hct i).add (ENNReal.Tendsto.mul (hbt.comp hφ.tendsto_atTop)
                (Or.inl (by simp)) hst (Or.inr (by simp)))).add_const (R * W i)
              have hright := (hrt.add (hut i)).add
                (ENNReal.Tendsto.mul (hbt.comp hφ.tendsto_atTop) (Or.inl (by simp))
                  ((ENNReal.continuous_const_mul hR).tendsto _ |>.comp
                    (hcont i (fun n => fs (φ n)) f hft)) (Or.inr (by simp)))
              simp only [one_mul] at hleft hright
              apply le_of_tendsto_of_tendsto hleft hright
              exact Eventually.of_forall (fun n => (add_le_add
                (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s))) le_rfl).trans_eq
                (hEq _ (hb _) _ (hfs (φ n)) i))
            rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup, ENNReal.iSup_add]
            exact iSup_le hfin
          let P (g : StationaryPolicy M) (v : ℕ → ℝ≥0∞) (i : ℕ) :=
            ∑' j, M.P (i, g.1 i) {j} * v j
          let Qf (g : StationaryPolicy M) (v : ℕ → ℝ≥0∞) (i : ℕ) := Q i (g.1 i) v
          have hKF (g : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) :
              K g n i v = ((Qf g)^[n] v) i := by
            induction n generalizing v with
            | zero => exact hKzero g i v
            | succ n ih => rw [hKsucc, Function.iterate_succ_apply]; exact ih _
          have hFF (g : StationaryPolicy M) (n i : ℕ) (v : ℕ → ℝ≥0∞) :
              F g.toPolicy i n v = ((P g)^[n] v) i := by
            induction n generalizing v with
            | zero => exact hstart g.toPolicy i v
            | succ n ih =>
              rw [show F g.toPolicy i (n + 1) v = F g.toPolicy i n (P g v) from by
                dsimp only [F]
                rw [hstateE]
                apply lintegral_congr_ae
                filter_upwards [hact g i n] with ω ha
                rw [show ω n = ((ω n).1, g.1 (ω n).1) from Prod.ext rfl ha]]
              rw [Function.iterate_succ_apply]
              exact ih _
          have hstatbound (g : StationaryPolicy M) (n i : ℕ) :
              F g.toPolicy i n W ≤ K g n i W + ∑ k ∈ Finset.range n, K g k 0 W := by
            rw [hFF, hKF]
            induction n generalizing i with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              calc
                P g ((P g)^[n] W) i ≤ P g (fun j => ((Qf g)^[n] W) j +
                    ∑ k ∈ Finset.range n, K g k 0 W) i := by
                  apply ENNReal.tsum_le_tsum
                  intro j
                  exact mul_le_mul' le_rfl (ih j)
                _ = P g ((Qf g)^[n] W) i + ∑ k ∈ Finset.range n, K g k 0 W := hlin _ _ _ _
                _ ≤ Qf g ((Qf g)^[n] W) i +
                    K g n 0 W + ∑ k ∈ Finset.range n, K g k 0 W := by
                  rw [show P g ((Qf g)^[n] W) i = M.P (i, g.1 i) {0} *
                    ((Qf g)^[n] W) 0 + Qf g ((Qf g)^[n] W) i from hsplit _ _ _]
                  rw [hKF g n 0 W]
                  rw [add_comm (M.P (i, g.1 i) {0} * _)]
                  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' (hp0 _ _))) le_rfl
                _ = _ := by rw [Finset.sum_range_succ]; ac_rfl
          have hces (v : ℕ → ℝ≥0∞) (hv : ∀ n, v n ≠ ∞)
              (ht : Tendsto v atTop (𝓝 0)) :
              Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, v k) atTop (𝓝 0) := by
            have hh := ((ENNReal.tendsto_toReal (by simp)).comp ht).cesaro
            have he : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ)⁻¹ *
                ∑ k ∈ Finset.range n, (v k).toReal) =
                (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, v k := by
              intro n
              by_cases hn : n = 0
              · subst n; simp
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
                ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
              simp [ENNReal.ofReal_toReal (hv _), ENNReal.ofReal_inv_of_pos (x := (n : ℝ)) (by exact_mod_cast (Nat.pos_of_ne_zero hn))]
            simpa only [Function.comp_def, he, ENNReal.toReal_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
          have hKfinite (g : StationaryPolicy M) (n i : ℕ) : K g n i W ≠ ∞ := by
            have hh : K g n i W ≤ W i := by
              induction n with
              | zero => rw [hKzero]
              | succ n ih =>
                rw [hKsucc]
                exact (hKmono _ _ _ (fun j => (le_add_of_nonneg_left zero_le).trans (h1Q j (g.1 j) (g.2 j)))).trans ih
            exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
          have htrans (g : StationaryPolicy M) (i : ℕ) :
              Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * F g.toPolicy i n W) atTop (𝓝 0) := by
            have hk : Tendsto (fun n => K g n i W) atTop (𝓝 0) := hkill g i
            have hcs := hces (fun n => K g n 0 W) (fun n => hKfinite g n 0) (hkill g 0)
            have hkt := ENNReal.Tendsto.mul ENNReal.tendsto_inv_nat_nhds_zero
              (Or.inr (by simp)) hk (Or.inr (by simp))
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (show Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * K g n i W + (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, K g k 0 W) atTop (𝓝 0) from by
                simpa only [mul_zero, zero_mul, zero_add] using hkt.add hcs) (fun _ => zero_le)
            intro n
            exact (mul_le_mul' le_rfl (hstatbound g n i)).trans_eq (mul_add _ _ _)
          let d (π : Policy M) (i n : ℕ) :=
            ∫⁻ ω, C (ω n).1 (ω n).2 ∂pathMeasure M π i
          have hcost (π : Policy M) (i n : ℕ) : costN M π n i = ∑ k ∈ Finset.range n, d π i k := by
            unfold costN
            rw [lintegral_finset_sum]
            intro k hk
            exact ENNReal.continuous_ofReal.measurable.comp (M.c_meas.comp (measurable_pi_apply k))
          have hFm (π : Policy M) (i n : ℕ) (v : ℕ → ℝ≥0∞) :
              Measurable (fun ω : ℕ → ℕ × A => v (ω n).1) :=
            (measurable_from_top (f := v)).comp (measurable_fst.comp (measurable_pi_apply n))
          have hFadd (π : Policy M) (i n : ℕ) (v z : ℕ → ℝ≥0∞) :
              F π i n (fun j => v j + z j) = F π i n v + F π i n z := by
            exact lintegral_add_left (hFm π i n v) _
          have hFconst (π : Policy M) (i n : ℕ) (k : ℝ≥0∞) : F π i n (fun _ => k) = k := by
            haveI := hprob π i
            simp [F]
          have hFscale (π : Policy M) (i n : ℕ) (v : ℕ → ℝ≥0∞) (k : ℝ≥0∞) :
              F π i n (fun j => k * v j) = k * F π i n v := by
            exact lintegral_const_mul _ (hFm π i n v)
          have hFmono (π : Policy M) (i n : ℕ) {v z : ℕ → ℝ≥0∞} (hh : ∀ j, v j ≤ z j) :
              F π i n v ≤ F π i n z := lintegral_mono (fun _ => hh _)
          have hUF (g : StationaryPolicy M) (i n : ℕ) : F g.toPolicy i n u ≠ ∞ :=
            ne_top_of_le_ne_top (ENNReal.mul_ne_top
              (ENNReal.add_ne_top.mpr ⟨hR, by simp⟩) (hFfinite g.toPolicy i n))
              ((hFmono _ _ _ hu).trans_eq (hFscale _ _ _ _ _))
          have hineq (i n : ℕ) : d f.toPolicy i n + F f.toPolicy i (n+1) u + R * F f.toPolicy i n W ≤
              ρ + F f.toPolicy i n u + R * F f.toPolicy i (n+1) W := by
            have hh := lintegral_mono_ae (μ := pathMeasure M f.toPolicy i)
              (show (fun ω => C (ω n).1 (ω n).2 + (∑' j, M.P (ω n) {j} * u j) + R * W (ω n).1) ≤ᵐ[pathMeasure M f.toPolicy i]
                (fun ω => ρ + u (ω n).1 + R * ∑' j, M.P (ω n) {j} * W j) from by
                  filter_upwards [hact f i n] with ω ha
                  rw [show ω n = ((ω n).1, f.1 (ω n).1) from Prod.ext rfl ha]
                  exact hlim _)
            haveI := hprob f.toPolicy i
            have hmC : Measurable (fun ω : ℕ → ℕ × A => C (ω n).1 (ω n).2) :=
              ENNReal.continuous_ofReal.measurable.comp (M.c_meas.comp (measurable_pi_apply n))
            have hmP (v : ℕ → ℝ≥0∞) : Measurable (fun ω : ℕ → ℕ × A => ∑' j, M.P (ω n) {j} * v j) :=
              (hsumMeas v).comp (measurable_pi_apply n)
            rw [lintegral_add_left (f := fun ω : ℕ → ℕ × A => C (ω n).1 (ω n).2 + ∑' j, M.P (ω n) {j} * u j) (hmC.add (hmP u)), lintegral_add_left hmC,
              lintegral_add_left (f := fun ω : ℕ → ℕ × A => ρ + u (ω n).1) (measurable_const.add (hFm f.toPolicy i n u)),
              lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ (hFm f.toPolicy i n W), lintegral_const_mul _ (hmP W)] at hh
            simpa only [← hstateE] using hh
          have htel (i n : ℕ) : costN M f.toPolicy n i + F f.toPolicy i n u + R * W i ≤
              n * ρ + u i + R * F f.toPolicy i n W := by
            induction n with
            | zero => simp [hcost, F, hstart]
            | succ n ih =>
              have hh := add_le_add ih (hineq i n)
              have hcan : F f.toPolicy i n u + R * F f.toPolicy i n W ≠ ∞ :=
                ENNReal.add_ne_top.mpr ⟨hUF f i n, ENNReal.mul_ne_top hR (hFfinite _ _ _)⟩
              apply (ENNReal.add_le_add_iff_right hcan).mp
              calc
                _ = (costN M f.toPolicy n i + F f.toPolicy i n u + R * W i) +
                    (d f.toPolicy i n + F f.toPolicy i (n+1) u + R * F f.toPolicy i n W) := by
                      rw [hcost, hcost, Finset.sum_range_succ]; ac_rfl
                _ ≤ (n * ρ + u i + R * F f.toPolicy i n W) +
                    (ρ + F f.toPolicy i n u + R * F f.toPolicy i (n+1) W) := hh
                _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl
          have hfavg (i : ℕ) : avgCost M f.toPolicy i ≤ ρ := by
            have hbound (n : ℕ) : costN M f.toPolicy n i ≤ n * ρ + u i + R * F f.toPolicy i n W :=
              (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans (htel i n))
            have hz : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * u i + R * ((n : ℝ≥0∞)⁻¹ * F f.toPolicy i n W)) atTop (𝓝 0) := by
              have h1 := ENNReal.Tendsto.mul ENNReal.tendsto_inv_nat_nhds_zero
                (Or.inr (hufin i)) tendsto_const_nhds (Or.inr (by simp))
              have h2 := (ENNReal.continuous_const_mul hR).tendsto 0 |>.comp (htrans f i)
              simpa only [Function.comp_def, mul_zero, zero_mul, zero_add] using h1.add h2
            have hlt : Tendsto (fun n : ℕ => ρ + ((n : ℝ≥0∞)⁻¹ * u i + R * ((n : ℝ≥0∞)⁻¹ * F f.toPolicy i n W))) atTop (𝓝 ρ) := by
              simpa using tendsto_const_nhds.add hz
            apply le_trans (limsup_le_limsup (f := atTop) (u := fun n : ℕ => (n : ℝ≥0∞)⁻¹ * costN M f.toPolicy n i) (v := fun n : ℕ => ρ + ((n : ℝ≥0∞)⁻¹ * u i + R * ((n : ℝ≥0∞)⁻¹ * F f.toPolicy i n W))) ?_) hlt.limsup_eq.le
            filter_upwards [eventually_ge_atTop 1] with n hn1
            calc
              (n : ℝ≥0∞)⁻¹ * costN M f.toPolicy n i ≤
                  (n : ℝ≥0∞)⁻¹ * (n * ρ + u i + R * F f.toPolicy i n W) := mul_le_mul' le_rfl (hbound n)
              _ = ρ + ((n : ℝ≥0∞)⁻¹ * u i + R * ((n : ℝ≥0∞)⁻¹ * F f.toPolicy i n W)) := by
                rw [mul_add, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)) (by simp)]
                simp only [one_mul]
                ac_rfl
          have hdBound (π : Policy M) (i n : ℕ) : d π i n ≤ F π i n W := by
            apply lintegral_mono_ae
            filter_upwards [hadm π i n] with ω ha
            exact (le_add_of_nonneg_right (a := C (ω n).1 (ω n).2) zero_le).trans
              ((le_add_of_nonneg_right zero_le).trans (hD _ _ ha))
          have hdfin (π : Policy M) (i n : ℕ) : d π i n ≠ ∞ :=
            ne_top_of_le_ne_top (hFfinite π i n) (hdBound π i n)
          have hcostfin (π : Policy M) (i n : ℕ) : costN M π n i ≠ ∞ := by
            rw [hcost]
            exact ENNReal.sum_ne_top.mpr (fun k hk => hdfin π i k)
          have hdiscstep (β : ℝ≥0∞) (hβ : β < 1) (π : Policy M) (i n : ℕ) :
              F π i n (V β) ≤ d π i n + β * F π i (n+1) (V β) := by
            have hmC : Measurable (fun ω : ℕ → ℕ × A => C (ω n).1 (ω n).2) :=
              ENNReal.continuous_ofReal.measurable.comp (M.c_meas.comp (measurable_pi_apply n))
            rw [show d π i n + β * F π i (n+1) (V β) =
                ∫⁻ ω, C (ω n).1 (ω n).2 + β * ∑' j, M.P (ω n) {j} * V β j ∂pathMeasure M π i from by
              rw [lintegral_add_left hmC, lintegral_const_mul β (f := fun ω : ℕ → ℕ × A => ∑' j, M.P (ω n) {j} * V β j) ((hsumMeas (V β)).comp (measurable_pi_apply n)), ← hstateE]]
            apply lintegral_mono_ae
            filter_upwards [hadm π i n] with ω ha
            rw [hBell]
            exact iInf_le _ (⟨(ω n).2, ha⟩ : M.U (ω n).1)
          have hdisctel (β : ℝ≥0∞) (hβ : β < 1) (π : Policy M) (i n : ℕ) :
              V β i ≤ (∑ k ∈ Finset.range n, β^k * d π i k) + β^n * F π i n (V β) := by
            induction n with
            | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, F, hstart, le_refl]
            | succ n ih =>
              calc
                V β i ≤ (∑ k ∈ Finset.range n, β^k * d π i k) + β^n * F π i n (V β) := ih
                _ ≤ (∑ k ∈ Finset.range n, β^k * d π i k) + β^n *
                    (d π i n + β * F π i (n+1) (V β)) := add_le_add le_rfl (mul_le_mul' le_rfl (hdiscstep β hβ π i n))
                _ = _ := by rw [Finset.sum_range_succ, mul_add, pow_succ, mul_assoc, add_assoc]
          have hgeom (β : ℝ≥0∞) (hβ : β < 1) :
              Tendsto (fun n : ℕ => (n : ℝ≥0∞) * β^n) atTop (𝓝 0) := by
            have hh := tendsto_pow_const_mul_const_pow_of_lt_one 1
              ENNReal.toReal_nonneg ((ENNReal.toReal_lt_toReal (ne_top_of_lt (hβ.trans ENNReal.one_lt_top)) (by simp)).mpr hβ)
            have he (n : ℕ) : ENNReal.ofReal ((n : ℝ)^1 * β.toReal^n) = (n : ℝ≥0∞) * β^n := by
              rw [pow_one, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal (ne_top_of_lt (hβ.trans ENNReal.one_lt_top)), ENNReal.ofReal_natCast]
            simpa only [he, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
          have htail (β : ℝ≥0∞) (hβ : β < 1) (π : Policy M) (i : ℕ) :
              Tendsto (fun n : ℕ => β^n * F π i n (V β)) atTop (𝓝 0) := by
            let k := W 0 / (1-β)
            have hk : k ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt (tsub_pos_iff_lt.mpr hβ))
            have hh (n : ℕ) : β^n * F π i n (V β) ≤
                β^n * (W i + k) + ((n : ℝ≥0∞)*β^n)*W 0 := by
              calc
                _ ≤ β^n * (F π i n W + k) := mul_le_mul' le_rfl
                  ((hFmono π i n (hVbound β hβ)).trans_eq (by rw [hFadd π i n W (fun _ => k), hFconst π i n k]))
                _ ≤ β^n * ((W i + n * W 0) + k) := mul_le_mul' le_rfl (add_le_add (hFbound π i n) le_rfl)
                _ = _ := by ring
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (show Tendsto (fun n : ℕ => β^n * (W i+k) + ((n : ℝ≥0∞)*β^n)*W 0) atTop (𝓝 0) from by
                have ht1 := (ENNReal.continuous_mul_const (show W i+k ≠ ∞ from ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hk⟩)).tendsto 0 |>.comp
                  (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hβ)
                have ht2 := (ENNReal.continuous_mul_const (show W 0 ≠ ∞ from ENNReal.ofReal_ne_top)).tendsto 0 |>.comp (hgeom β hβ)
                simpa only [Function.comp_def, zero_mul, zero_add] using ht1.add ht2) (fun _ => zero_le) hh
          have habel (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (q k z : ℝ)
              (hq : 0 ≤ q) (hk : 0 ≤ k) (hz : 0 ≤ z) (hz1 : z < 1)
              (hs : ∀ n : ℕ, (∑ j ∈ Finset.range n, a j) ≤ q*n+k) (n : ℕ) :
              (∑ j ∈ Finset.range n, z^j*a j) ≤ q/(1-z)+k := by
            have hi (n : ℕ) : (∑ j ∈ Finset.range n, z^j*a j) +
                z^n*(q*n+k-∑ j ∈ Finset.range n, a j) ≤ q*(∑ j ∈ Finset.range n, z^j)+k := by
              induction n with
              | zero => simp
              | succ n ih =>
                have hp := mul_nonneg (mul_nonneg (pow_nonneg hz n) (sub_nonneg.mpr hz1.le))
                  (sub_nonneg.mpr (hs (n+1)))
                simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, pow_succ] at hp ⊢
                nlinarith only [ih, hp]
            have hp := mul_nonneg (pow_nonneg hz n) (sub_nonneg.mpr (hs n))
            have hg : (∑ j ∈ Finset.range n, z^j) ≤ (1-z)⁻¹ := by
              rw [← tsum_geometric_of_lt_one hz hz1]
              exact (summable_geometric_of_lt_one hz hz1).sum_le_tsum (Finset.range n) (fun j hj => pow_nonneg hz j)
            have hm := mul_le_mul_of_nonneg_left hg hq
            rw [div_eq_mul_inv]
            linarith [hi n]
          have hloweravg (π : Policy M) (i : ℕ) : ρ ≤ avgCost M π i := by
            refine le_limsup_of_le (by isBoundedDefault) ?_
            intro q hq
            by_cases hqtop : q = ∞
            · simp [hqtop]
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.and (eventually_ge_atTop 1))
            let a : ℕ → ℝ := fun n => (d π i n).toReal
            let k : ℝ := ∑ j ∈ Finset.range N, a j
            have ha (n : ℕ) : 0 ≤ a n := ENNReal.toReal_nonneg
            have hk : 0 ≤ k := Finset.sum_nonneg (fun j hj => ha j)
            have hcs (n : ℕ) : (costN M π n i).toReal = ∑ j ∈ Finset.range n, a j := by
              rw [hcost, ENNReal.toReal_sum (fun j hj => hdfin π i j)]
            have hs (n : ℕ) : (∑ j ∈ Finset.range n, a j) ≤ q.toReal*n+k := by
              by_cases hn : N ≤ n
              · have hn1 : 1 ≤ n := (hN n hn).2
                have hh := (hN n hn).1
                have hh' := ENNReal.toReal_mono hqtop hh
                rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcs] at hh'
                have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
                have hh'' : (∑ j ∈ Finset.range n, a j) ≤ q.toReal*n := by
                  apply (div_le_iff₀ hnpos).mp
                  simpa only [div_eq_mul_inv, mul_comm] using hh'
                linarith
              · have hsub : (∑ j ∈ Finset.range n, a j) ≤ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j hj hj' => ha j)
                exact hsub.trans (le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg n)))
            have hv (β : ℝ≥0∞) (hβ : β < 1) :
                (V β i).toReal ≤ q.toReal/(1-β.toReal)+k := by
              let cap : ℝ := q.toReal/(1-β.toReal)+k
              have hβfin : β ≠ ∞ := ne_top_of_lt (hβ.trans ENNReal.one_lt_top)
              have hβreal : β.toReal < 1 := by
                simpa using (ENNReal.toReal_lt_toReal hβfin (by simp)).mpr hβ
              have hcap : 0 ≤ cap := add_nonneg (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hβreal.le)) hk
              have hsum (n : ℕ) : (∑ j ∈ Finset.range n, β^j*d π i j) ≤ ENNReal.ofReal cap := by
                have hh := habel a ha q.toReal k β.toReal ENNReal.toReal_nonneg hk ENNReal.toReal_nonneg hβreal hs n
                have hh' := ENNReal.ofReal_le_ofReal hh
                convert hh' using 1
                rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (pow_nonneg ENNReal.toReal_nonneg j) (ha j))]
                apply Finset.sum_congr rfl
                intro j hj
                rw [ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal hβfin, ENNReal.ofReal_toReal (hdfin π i j)]
              have hh : V β i ≤ ENNReal.ofReal cap := by
                have ht : Tendsto (fun n : ℕ => ENNReal.ofReal cap + β^n * F π i n (V β)) atTop (𝓝 (ENNReal.ofReal cap + 0)) := tendsto_const_nhds.add (htail β hβ π i)
                simp only [add_zero] at ht
                exact ge_of_tendsto ht (Eventually.of_forall (fun n =>
                  (hdisctel β hβ π i n).trans (add_le_add (hsum n) le_rfl)))
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hcap)
            have hnorm (n : ℕ) : r (b (φ n)) ≤ q + (1-b (φ n))*ENNReal.ofReal k + (1-b (φ n))*R*W i := by
              let β := b (φ n)
              have hβ : β < 1 := hb _
              have hβfin : β ≠ ∞ := ne_top_of_lt (hβ.trans ENNReal.one_lt_top)
              have hδ : 0 < 1-β.toReal := by
                have hh := (ENNReal.toReal_lt_toReal hβfin (by simp)).mpr hβ
                simp only [ENNReal.toReal_one] at hh
                linarith
              have hδof : ENNReal.ofReal (1-β.toReal) = 1-β := by
                rw [← show (1-β).toReal = 1-β.toReal from by rw [ENNReal.toReal_sub_of_le hβ.le (by simp), ENNReal.toReal_one]]
                exact ENNReal.ofReal_toReal (ENNReal.sub_ne_top (by simp))
              have hLow : r β ≤ (1-β)*V β i + (1-β)*R*W i := by
                calc
                  r β = (1-β)*V β 0 := rfl
                  _ ≤ (1-β)*(V β i+R*W i) := mul_le_mul' le_rfl
                    ((hlower β hβ i).trans (add_le_add le_rfl (mul_le_mul' (hrbound β hβ) le_rfl)))
                  _ = _ := by ring
              have hcap : 0 ≤ q.toReal/(1-β.toReal)+k := add_nonneg
                (div_nonneg ENNReal.toReal_nonneg hδ.le) hk
              have hv' : V β i ≤ ENNReal.ofReal (q.toReal/(1-β.toReal)+k) :=
                (ENNReal.le_ofReal_iff_toReal_le (hVfinite β hβ i) hcap).mpr (hv β hβ)
              have heReal : (1-β.toReal)*(q.toReal/(1-β.toReal)+k) = q.toReal+(1-β.toReal)*k := by
                field_simp [ne_of_gt hδ]
                <;> ring
              have he := congrArg ENNReal.ofReal heReal
              rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hδ.le hk),
                ENNReal.ofReal_mul hδ.le, hδof, ENNReal.ofReal_toReal hqtop] at he
              exact hLow.trans ((add_le_add (mul_le_mul' le_rfl hv') le_rfl).trans_eq
                (by rw [he]))
            have hδt : Tendsto (fun n => 1-b (φ n)) atTop (𝓝 (0 : ℝ≥0∞)) := by
              simpa only [Function.comp_def, tsub_self] using (ENNReal.tendsto_sub (a := 1) (b := 1) (Or.inl (by simp))).comp
                (tendsto_const_nhds.prodMk_nhds (hbt.comp hφ.tendsto_atTop))
            have hright : Tendsto (fun n => q+(1-b (φ n))*ENNReal.ofReal k+(1-b (φ n))*R*W i) atTop (𝓝 q) := by
              have ht1 := (ENNReal.continuous_mul_const (show ENNReal.ofReal k ≠ ∞ from ENNReal.ofReal_ne_top)).tendsto 0 |>.comp hδt
              have ht2 := (ENNReal.continuous_mul_const (show R*W i ≠ ∞ from ENNReal.mul_ne_top hR ENNReal.ofReal_ne_top)).tendsto 0 |>.comp hδt
              simpa only [Function.comp_def, zero_mul, add_zero, mul_assoc] using (tendsto_const_nhds.add ht1).add ht2
            exact le_of_tendsto_of_tendsto hrt hright (Eventually.of_forall hnorm)
          refine ⟨f, fun i => le_antisymm ?_ ?_⟩
          · exact (hfavg i).trans (le_iInf (fun π => hloweravg π i))
          · exact iInf_le _ f.toPolicy
