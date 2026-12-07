-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_10_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:11:39.600881+00:00
-- url     : https://prove2.me/submissions/a262855b-cb6e-4b85-a1ee-bd7f8ab07f6e

import Mathlib
import Definitions.hex_dd.hex_bc.Def_BauerleRiederMDP_LQ_Supplement_LROrder
import Definitions.hex_0b.hex_cf.Def_BauerleRiederMDP_LQ_Supplement_BayesStopping
import Definitions.hex_4f.hex_d4.Def_BauerleRiederMDP_LQ_Supplement_BayesStopping_mdp
import Definitions.hex_4f.hex_02.Def_BauerleRiederMDP_LQ_Supplement_BayesStopping_J
import Definitions.hex_53.hex_fc.Def_BauerleRiederMDP_LQ_Supplement_BayesStopping_cThr

open MeasureTheory ProbabilityTheory

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 10.3.4** (corrected positive-part bound) (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 10.3.4, p.324, PDF 332, Bayesian stopping problem of §10.3.4, pp.323–324,
PDF 331–332). If the density `q(z|θ)` is `MTP_2` in `z` and `θ`, then the functions
`(x, i) ↦ J_n(x, i)` and `i ↦ c_n(i)` are increasing for all `n`.

**Formalization Note.** The order on `I` is `i ≤ i′ :⇔ μ̂(·|i) ≤_lr μ̂(·|i′)` (p.324,
Definition B.3.5) and on `E = ℝ × I` it is `(x, i) ≤ (x′, i′) :⇔ x ≤ x′, i ≤ i′`. `MTP_2` of the
bivariate density means `q(z|θ′) q(z′|θ) ≤ q(z|θ) q(z′|θ′)` for `z ≤ z′`, `θ ≤ θ′` in `Θ`. The
printed assumption `sup_θ ∫ z Q(dz|θ) < ∞` made for (B_N) (p.324) is corrected to the positive part
`∫ z⁺ Q(dz|θ)`, the quantity (B_N) actually bounds. `J_n` is the `n`-stage value function (`J_0(x, i) = x`), and
`c_n` is stated for `n ≥ 1`. `μ̂` and `Φ̂` are any measurable kernel and update with the Bayes
identity of `BayesStopping.bayes`, in particular those of a sequential sufficient statistic. -/
theorem solution {SΘ : Set ℝ} {I : Type} [MeasurableSpace I] (P : BayesStopping SΘ I)
    (hbound : ∃ C : ℝ, ∀ θ, ∫⁻ z, ENNReal.ofReal z ∂(P.Qk θ) ≤ ENNReal.ofReal C)
    (hMTP2 : ∀ (z z' : ℝ) (θ θ' : SΘ), z ≤ z' → θ ≤ θ' → P.q z θ' * P.q z' θ ≤ P.q z θ * P.q z' θ') :
    (∀ (n : ℕ) (x x' : ℝ) (i i' : I), x ≤ x' → LROrder (P.muhat i) (P.muhat i') →
        P.J n x i ≤ P.J n x' i') ∧
      ∀ n : ℕ, 1 ≤ n → ∀ i i' : I, LROrder (P.muhat i) (P.muhat i') → P.cThr n i ≤ P.cThr n i' := by
        have tr : ∀ r : ℝ, ((r:EReal)).toENNReal = ENNReal.ofReal r := fun r => by
          rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]
        have pm : ∀ r : ℝ, ((r:EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
          intro r
          rcases le_total r 0 with h | h
          · rw [max_eq_right (by exact_mod_cast h), EReal.toENNReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left (by exact_mod_cast h), tr]
        have pmn : ∀ r : ℝ, ((-(r:EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-r) := by
          intro r; rw [← EReal.coe_neg, pm]
        have cnn : ∀ n : NNReal, (((n:ENNReal)) : EReal) = ((n:ℝ):EReal) := fun n => rfl
        have E1 : ∀ v : EReal, ((v ⊔ 0).toENNReal : EReal) + -(((-v) ⊔ 0).toENNReal : EReal) = v := by
          intro v
          induction v using EReal.rec with
          | bot => simp
          | top => simp
          | coe r =>
            rw [pm, pmn]
            rcases le_total r 0 with h | h
            · rw [ENNReal.ofReal_of_nonpos h, EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
              simp
            · rw [ENNReal.ofReal_of_nonpos (show -r ≤ 0 by linarith), EReal.coe_ennreal_ofReal,
                max_eq_left h]
              simp
        have E2 : ∀ p n p' n' : ENNReal, p + n' ≤ p' + n → (n' = ⊤ → n = ⊤) →
            ((p : EReal) + -(n : EReal)) ≤ (p' : EReal) + -(n' : EReal) := by
          intro p n p' n' h1 h2
          by_cases hn : n = ⊤
          · subst hn; simp
          have hn' : n' ≠ ⊤ := fun h => hn (h2 h)
          by_cases hp : p = ⊤
          · subst hp
            have : p' = ⊤ := by
              have h3 : p' + n = ⊤ := top_le_iff.mp (by simpa using h1)
              rcases ENNReal.add_eq_top.mp h3 with h | h
              · exact h
              · exact absurd h hn
            subst this
            lift n to NNReal using hn; lift n' to NNReal using hn'
            rw [cnn, cnn, ← EReal.coe_neg, ← EReal.coe_neg]
            simp
          by_cases hp' : p' = ⊤
          · subst hp'
            lift n' to NNReal using hn'
            rw [cnn n', ← EReal.coe_neg]
            simp
          lift n to NNReal using hn; lift n' to NNReal using hn'
          lift p to NNReal using hp; lift p' to NNReal using hp'
          have h1' : (p:ℝ) + n' ≤ p' + n := by exact_mod_cast h1
          rw [cnn, cnn, cnn, cnn, ← EReal.coe_neg, ← EReal.coe_neg,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
        have E3 : ∀ x y : ENNReal, ((((x:EReal) + -(y:EReal)) ⊔ 0).toENNReal + y =
            ((-((x:EReal) + -(y:EReal))) ⊔ 0).toENNReal + x) ∧
            ((-((x:EReal) + -(y:EReal))) ⊔ 0).toENNReal ≤ y ∧ (((x:EReal) + -(y:EReal)) ⊔ 0).toENNReal ≤ x := by
          intro x y
          by_cases hy : y = ⊤
          · subst hy; simp
          by_cases hx : x = ⊤
          · subst hx
            lift y to NNReal using hy
            rw [cnn, ← EReal.coe_neg]
            simp
          lift y to NNReal using hy; lift x to NNReal using hx
          rw [cnn, cnn, ← EReal.coe_neg, ← EReal.coe_add, pm, pmn]
          have hx0 := x.2; have hy0 := y.2
          refine ⟨?_, ?_, ?_⟩
          · rw [← ENNReal.ofReal_coe_nnreal (p := y), ← ENNReal.ofReal_coe_nnreal (p := x)]
            rcases le_total (x:ℝ) y with h | h
            · rw [ENNReal.ofReal_of_nonpos (by linarith : (x:ℝ) + -y ≤ 0), zero_add,
                ← ENNReal.ofReal_add (p := -((x:ℝ) + -y)) (q := x) (by linarith) hx0]; congr 1; ring
            · rw [ENNReal.ofReal_of_nonpos (by linarith : -((x:ℝ) + -y) ≤ 0), zero_add,
                ← ENNReal.ofReal_add (p := ((x:ℝ) + -y)) (q := y) (by linarith) hy0]; congr 1; ring
          · rw [← ENNReal.ofReal_coe_nnreal (p := y)]; apply ENNReal.ofReal_le_ofReal; linarith
          · rw [← ENNReal.ofReal_coe_nnreal (p := x)]; apply ENNReal.ofReal_le_ofReal; linarith
        have pmeas : ∀ {α : Type} [MeasurableSpace α] (v : α → EReal), Measurable v →
            Measurable (fun y => (v y ⊔ 0).toENNReal) ∧ Measurable (fun y => ((-v y) ⊔ 0).toENNReal) :=
          fun v hv => ⟨measurable_ereal_toENNReal.comp (hv.max measurable_const),
            measurable_ereal_toENNReal.comp (hv.neg.max measurable_const)⟩
        have E4 : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (v w : α → EReal),
            (∀ᵐ y ∂μ, v y ≤ w y) → MDPFinance.Bellman.erealIntegral μ v ≤ MDPFinance.Bellman.erealIntegral μ w := by
          intro α _ μ v w h
          unfold MDPFinance.Bellman.erealIntegral
          apply add_le_add
          · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae (h.mono fun y hy =>
              EReal.toENNReal_le_toENNReal (max_le_max hy le_rfl)))
          · exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
              (lintegral_mono_ae (h.mono fun y hy =>
              EReal.toENNReal_le_toENNReal (max_le_max (EReal.neg_le_neg_iff.mpr hy) le_rfl))))
        have E5 : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
            (κ : Kernel β γ) (η : Kernel α β) (a : α) (F : γ → EReal), Measurable F →
            MDPFinance.Bellman.erealIntegral ((κ ∘ₖ η) a) F ≤ MDPFinance.Bellman.erealIntegral (η a) (fun b => MDPFinance.Bellman.erealIntegral (κ b) F) ∧
            (∫⁻ c, (F c ⊔ 0).toENNReal ∂((κ ∘ₖ η) a) ≠ ⊤ →
              MDPFinance.Bellman.erealIntegral (η a) (fun b => MDPFinance.Bellman.erealIntegral (κ b) F) ≤ MDPFinance.Bellman.erealIntegral ((κ ∘ₖ η) a) F) := by
          intro α β γ _ _ _ κ η a F hF
          obtain ⟨hP, hN⟩ := pmeas F hF
          unfold MDPFinance.Bellman.erealIntegral
          rw [Kernel.lintegral_comp _ _ _ hP, Kernel.lintegral_comp _ _ _ hN]
          set P := fun b => ∫⁻ c, (F c ⊔ 0).toENNReal ∂κ b
          set Nn := fun b => ∫⁻ c, ((-F c) ⊔ 0).toENNReal ∂κ b
          have hPm : Measurable P := hP.lintegral_kernel
          have hNm : Measurable Nn := hN.lintegral_kernel
          have key : ∀ b, _ := fun b => E3 (P b) (Nn b)
          have hid : ∫⁻ b, P b ∂η a + ∫⁻ b, ((-((P b : EReal) + -(Nn b : EReal))) ⊔ 0).toENNReal ∂η a =
              ∫⁻ b, (((P b : EReal) + -(Nn b : EReal)) ⊔ 0).toENNReal ∂η a + ∫⁻ b, Nn b ∂η a := by
            rw [← lintegral_add_left hPm, ← lintegral_add_right _ hNm]
            congr 1; ext b; rw [(key b).1, add_comm]
          refine ⟨E2 _ _ _ _ hid.le (fun h => top_le_iff.mp (h ▸ lintegral_mono fun b => (key b).2.1)), ?_⟩
          intro hfin
          refine E2 _ _ _ _ hid.symm.le (fun h => ?_)
          rw [h, add_top] at hid
          rcases ENNReal.add_eq_top.mp hid with h' | h'
          · exact absurd h' hfin
          · exact h'
        have E7 : ∀ {α : Type} [MeasurableSpace α] (x : α) (v : α → EReal), Measurable v →
            MDPFinance.Bellman.erealIntegral (Measure.dirac x) v = v x := by
          intro α _ x v hv
          unfold MDPFinance.Bellman.erealIntegral
          rw [lintegral_dirac' _ (pmeas v hv).1, lintegral_dirac' _ (pmeas v hv).2, E1]
        have E8 : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (φ : α → β)
            (v : β → EReal), Measurable φ → Measurable v →
            MDPFinance.Bellman.erealIntegral (μ.map φ) v = MDPFinance.Bellman.erealIntegral μ (fun y => v (φ y)) := by
          intro α β _ _ μ φ v hφ hv
          unfold MDPFinance.Bellman.erealIntegral
          rw [lintegral_map (pmeas v hv).1 hφ, lintegral_map (pmeas v hv).2 hφ]
        have E9 : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (v : α → EReal),
            MDPFinance.Bellman.erealIntegral μ v ≤ ((∫⁻ y, (v y ⊔ 0).toENNReal ∂μ : ENNReal) : EReal) := by
          intro α _ μ v
          unfold MDPFinance.Bellman.erealIntegral
          have : -((∫⁻ y, ((-v y) ⊔ 0).toENNReal ∂μ : ENNReal) : EReal) ≤ 0 := by
            rw [EReal.neg_le, neg_zero]; exact EReal.coe_ennreal_nonneg _
          calc _ ≤ ((∫⁻ y, (v y ⊔ 0).toENNReal ∂μ : ENNReal) : EReal) + 0 := add_le_add le_rfl this
            _ = _ := add_zero _
        have tRe : ∀ t : ℝ, (ENNReal.ofReal t).toReal = max t 0 := fun t => by rw [ENNReal.toReal_ofReal']
        have E6p : ∀ (a : ℝ) (w : EReal),
            ((((a:EReal) + w) ⊔ 0).toENNReal + (ENNReal.ofReal (-a) + ((-w) ⊔ 0).toENNReal) =
              ((-((a:EReal) + w)) ⊔ 0).toENNReal + (ENNReal.ofReal a + (w ⊔ 0).toENNReal)) ∧
            ((-w) ⊔ 0).toENNReal ≤ ((-((a:EReal) + w)) ⊔ 0).toENNReal + ENNReal.ofReal a ∧
            ((-((a:EReal) + w)) ⊔ 0).toENNReal ≤ ((-w) ⊔ 0).toENNReal + ENNReal.ofReal (-a) := by
          intro a w
          induction w using EReal.rec with
          | bot => simp
          | top => simp
          | coe r =>
            rw [← EReal.coe_add, pm, pmn, pm, pmn]
            refine ⟨?_, ?_, ?_⟩
            · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
              rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
                ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
              simp only [tRe, max_def]; split_ifs <;> linarith
            · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
              rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
              simp only [tRe, max_def]; split_ifs <;> linarith
            · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
              rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
              simp only [tRe, max_def]; split_ifs <;> linarith
        have E6a : ∀ (a : ℝ) (A B : ENNReal), (a : EReal) + ((A : EReal) + -(B : EReal)) =
            ((A + ENNReal.ofReal a : ENNReal) : EReal) + -((B + ENNReal.ofReal (-a) : ENNReal) : EReal) := by
          intro a A B
          by_cases hB : B = ⊤
          · subst hB; simp
          by_cases hA : A = ⊤
          · subst hA
            lift B to NNReal using hB
            obtain ⟨m, hm⟩ : ∃ m : NNReal, ((B : ENNReal) + ENNReal.ofReal (-a) : ENNReal) = m :=
              ⟨_, (ENNReal.coe_toNNReal (by finiteness)).symm⟩
            rw [top_add, hm, cnn, cnn, ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_ennreal_top,
              EReal.top_add_coe, EReal.top_add_coe, EReal.coe_add_top]
          lift A to NNReal using hA; lift B to NNReal using hB
          rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, cnn, cnn, EReal.coe_ennreal_ofReal,
            EReal.coe_ennreal_ofReal]
          rw [show ((max a 0 : ℝ) : EReal) = ((max a 0 : ℝ) : EReal) from rfl]
          rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg,
            ← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [max_def]; split_ifs <;> linarith
        have E6 : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (a : ℝ)
            (v : α → EReal), Measurable v →
            MDPFinance.Bellman.erealIntegral μ (fun y => (a:EReal) + v y) = (a:EReal) + MDPFinance.Bellman.erealIntegral μ v := by
          intro α _ μ _ a v hv
          have hav : Measurable (fun y => (a:EReal) + v y) := measurable_const.add hv
          obtain ⟨h1, h2⟩ := pmeas v hv
          obtain ⟨h3, h4⟩ := pmeas _ hav
          unfold MDPFinance.Bellman.erealIntegral
          rw [E6a]
          beta_reduce
          have hc : ∀ (c : ENNReal) (f : α → ENNReal), Measurable f →
              ∫⁻ y, (f y + c) ∂μ = ∫⁻ y, f y ∂μ + c := fun c f hf => by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          have hid : ∫⁻ y, (((a:EReal) + v y) ⊔ 0).toENNReal ∂μ +
              (∫⁻ y, ((-v y) ⊔ 0).toENNReal ∂μ + ENNReal.ofReal (-a)) =
              ∫⁻ y, ((-((a:EReal) + v y)) ⊔ 0).toENNReal ∂μ +
              (∫⁻ y, (v y ⊔ 0).toENNReal ∂μ + ENNReal.ofReal a) := by
            rw [← hc _ _ h2, ← hc _ _ h1, ← lintegral_add_left h3, ← lintegral_add_left h4]
            congr 1; ext y; rw [add_comm _ (ENNReal.ofReal (-a)), add_comm _ (ENNReal.ofReal a)]
            exact (E6p a (v y)).1
          have hB : ∫⁻ y, ((-v y) ⊔ 0).toENNReal ∂μ ≤
              ∫⁻ y, ((-((a:EReal) + v y)) ⊔ 0).toENNReal ∂μ + ENNReal.ofReal a :=
            (lintegral_mono fun y => (E6p a (v y)).2.1).trans (hc _ _ h4).le
          have hY : ∫⁻ y, ((-((a:EReal) + v y)) ⊔ 0).toENNReal ∂μ ≤
              ∫⁻ y, ((-v y) ⊔ 0).toENNReal ∂μ + ENNReal.ofReal (-a) :=
            (lintegral_mono fun y => (E6p a (v y)).2.2).trans (hc _ _ h2).le
          apply le_antisymm
          · apply E2 _ _ _ _ (le_of_eq (by rw [hid, add_comm]))
            intro h
            rcases ENNReal.add_eq_top.mp h with h | h
            · rw [h, top_le_iff] at hB
              rcases ENNReal.add_eq_top.mp hB with h' | h'
              · exact h'
              · exact absurd h' ENNReal.ofReal_ne_top
            · exact absurd h ENNReal.ofReal_ne_top
          · apply E2 _ _ _ _ (le_of_eq (by rw [hid, add_comm]))
            intro h; rw [h, top_le_iff] at hY; exact hY
        obtain ⟨C, hC⟩ := hbound
        set Qh : Kernel I ℝ := P.Qk ∘ₖ P.muhat with hQh
        have hQhp : ∀ i, IsProbabilityMeasure (Qh i) := fun i => by rw [hQh]; infer_instance
        have hQhC : ∀ i, ∫⁻ z, ENNReal.ofReal z ∂(Qh i) ≤ ENNReal.ofReal C := by
          intro i
          rw [hQh, Kernel.lintegral_comp _ _ _ ENNReal.measurable_ofReal]
          calc ∫⁻ θ, ∫⁻ z, ENNReal.ofReal z ∂(P.Qk θ) ∂(P.muhat i) ≤ ∫⁻ θ, ENNReal.ofReal C ∂(P.muhat i) :=
                lintegral_mono fun θ => hC θ
            _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
        -- kernel of the MDP
        have Qint : ∀ (N k : ℕ) (v : Bool × ℝ × I → ENNReal), Measurable v → ∀ (s : Bool × ℝ × I) (a : Bool),
            ∫⁻ y, v y ∂((P.mdp N).Q k (s, a)) = if s.1 = false ∧ a = false then
              ∫⁻ z, v (false, z, P.Phihat (s.2.2, z)) ∂(Qh s.2.2) else v (true, s.2.1, s.2.2) := by
          intro N k v hv s a
          simp only [BayesStopping.mdp, Kernel.piecewise_apply]
          by_cases h : s.1 = false ∧ a = false
          · rw [if_pos (by simpa using h), if_pos h, Kernel.comap_apply,
              Kernel.map_apply _ (measurable_const.prodMk (measurable_snd.prodMk P.Phihat_meas)),
              lintegral_map hv (measurable_const.prodMk (measurable_snd.prodMk P.Phihat_meas)),
              Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
            exact lintegral_map ((hv.comp (measurable_const.prodMk (measurable_snd.prodMk P.Phihat_meas)) :
                Measurable fun a : I × ℝ => v (false, a.2, P.Phihat a))) measurable_prodMk_left
          · rw [if_neg (by simpa using h), if_neg h, Kernel.deterministic_apply, lintegral_dirac' _ hv]
        have QE : ∀ (N k : ℕ) (v : Bool × ℝ × I → EReal), Measurable v → ∀ (s : Bool × ℝ × I) (a : Bool),
            MDPFinance.Bellman.erealIntegral ((P.mdp N).Q k (s, a)) v = if s.1 = false ∧ a = false then
              MDPFinance.Bellman.erealIntegral (Qh s.2.2) (fun z => v (false, z, P.Phihat (s.2.2, z)))
              else v (true, s.2.1, s.2.2) := by
          intro N k v hv s a
          unfold MDPFinance.Bellman.erealIntegral
          rw [Qint N k _ (pmeas v hv).1, Qint N k _ (pmeas v hv).2]
          split_ifs
          · rfl
          · exact E1 _
        obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |P.c| + max C 0 := ⟨_, rfl⟩
        have hK0 : 0 ≤ K := by rw [hK]; positivity
        have hcK : ENNReal.ofReal (-P.c) + ENNReal.ofReal C ≤ ENNReal.ofReal K := by
          rw [hK, ENNReal.ofReal_add (abs_nonneg _) (le_max_right _ _)]
          gcongr
          · exact neg_le_abs _
          · exact le_max_left _ _
        obtain ⟨W, hW0, hWs⟩ : ∃ W : ℕ → ℝ → I → EReal, (∀ x i, W 0 x i = x) ∧
            (∀ m x i, W (m+1) x i = max (x:EReal) (((-P.c : ℝ) : EReal) +
              MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z))))) :=
          ⟨fun m => Nat.rec (fun x _ => (x:EReal)) (fun m Wm x i => max (x:EReal) (((-P.c : ℝ) : EReal) +
              MDPFinance.Bellman.erealIntegral (Qh i) (fun z => Wm z (P.Phihat (i, z))))) m,
           fun _ _ => rfl, fun _ _ _ => rfl⟩
        have hEIm : ∀ (F : I × ℝ → EReal), Measurable F →
            Measurable (fun i => MDPFinance.Bellman.erealIntegral (Qh i) (fun z => F (i, z))) := by
          intro F hF
          unfold MDPFinance.Bellman.erealIntegral
          exact (measurable_coe_ennreal_ereal.comp (pmeas F hF).1.lintegral_kernel_prod_right').add
            (measurable_coe_ennreal_ereal.comp (pmeas F hF).2.lintegral_kernel_prod_right').neg
        have hWm : ∀ m, Measurable (fun p : ℝ × I => W m p.1 p.2) := by
          intro m
          induction m with
          | zero => simp only [hW0]; exact measurable_coe_real_ereal.comp measurable_fst
          | succ m ih =>
            simp only [hWs]
            exact (measurable_coe_real_ereal.comp measurable_fst).max (Measurable.const_add
              ((hEIm (fun p : I × ℝ => W m p.2 (P.Phihat p))
              (ih.comp (measurable_snd.prodMk P.Phihat_meas))).comp measurable_snd) _)
        have tmax : ∀ x : EReal, (x ⊔ 0).toENNReal = x.toENNReal := fun x => by
          rcases le_total x 0 with h | h
          · rw [max_eq_right h, EReal.toENNReal_zero, EReal.toENNReal_of_nonpos h]
          · rw [max_eq_left h]
        have hWb : ∀ m x i, (W m x i ⊔ 0).toENNReal ≤ ENNReal.ofReal x + m * ENNReal.ofReal K := by
          intro m
          induction m with
          | zero => intro x i; rw [hW0, pm]; simp
          | succ m ih =>
            intro x i
            rw [hWs, tmax]
            have hE : (MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z)))).toENNReal
                ≤ ENNReal.ofReal C + m * ENNReal.ofReal K := by
              refine (EReal.toENNReal_le_toENNReal (E9 _ _)).trans ?_
              rw [EReal.toENNReal_coe]
              calc ∫⁻ z, (W m z (P.Phihat (i, z)) ⊔ 0).toENNReal ∂(Qh i)
                  ≤ ∫⁻ z, (ENNReal.ofReal z + m * ENNReal.ofReal K) ∂(Qh i) := lintegral_mono fun z => ih z _
                _ = ∫⁻ z, ENNReal.ofReal z ∂(Qh i) + m * ENNReal.ofReal K := by
                    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
                _ ≤ _ := by gcongr; exact hQhC i
            rcases le_total (x:EReal) (((-P.c : ℝ) : EReal) +
                MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z)))) with h | h
            · rw [max_eq_right h]
              refine EReal.toENNReal_add_le.trans ?_
              rw [tr]
              calc ENNReal.ofReal (-P.c) + _ ≤ ENNReal.ofReal (-P.c) + (ENNReal.ofReal C + m * ENNReal.ofReal K) :=
                    add_le_add le_rfl hE
                _ = (ENNReal.ofReal (-P.c) + ENNReal.ofReal C) + m * ENNReal.ofReal K := by ring
                _ ≤ ENNReal.ofReal K + m * ENNReal.ofReal K := by gcongr
                _ ≤ ENNReal.ofReal x + ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal K := by
                    push_cast; rw [add_mul, one_mul, add_comm (ENNReal.ofReal K)]; exact le_add_self
            · rw [max_eq_left h, tr]; exact le_self_add
        obtain ⟨Wf, hWf⟩ : ∃ Wf : ℕ → Bool × ℝ × I → EReal, ∀ m s, Wf m s =
            if s.1 = false then W m s.2.1 s.2.2 else 0 := ⟨_, fun _ _ => rfl⟩
        have hWfm : ∀ m, Measurable (Wf m) := fun m => by
          have : Wf m = fun s => if s.1 = false then W m s.2.1 s.2.2 else 0 := funext (hWf m)
          rw [this]
          exact Measurable.ite (measurable_fst (measurableSet_singleton false))
            ((hWm m).comp measurable_snd) measurable_const
        obtain ⟨Cm, hCm⟩ : ∃ Cm : ℕ → I → EReal, ∀ m i, Cm m i = ((-P.c : ℝ) : EReal) +
            MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z))) := ⟨_, fun _ _ => rfl⟩
        have hCmm : ∀ m, Measurable (Cm m) := fun m => by
          have : Cm m = fun i => ((-P.c : ℝ) : EReal) +
            MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z))) := funext (hCm m)
          rw [this]
          exact Measurable.const_add (hEIm (fun p : I × ℝ => W m p.2 (P.Phihat p))
              ((hWm m).comp (measurable_snd.prodMk P.Phihat_meas))) _
        obtain ⟨thr, hthr⟩ : ∃ thr : ℕ → Bool × ℝ × I → Bool, ∀ m s, thr m s =
            if Cm m s.2.2 ≤ (s.2.1 : EReal) then true else false := ⟨_, fun _ _ => rfl⟩
        have hthrm : ∀ m, Measurable (thr m) := fun m => by
          have : thr m = fun s => if Cm m s.2.2 ≤ (s.2.1 : EReal) then true else false := funext (hthr m)
          rw [this]
          exact Measurable.ite (measurableSet_le ((hCmm m).comp (measurable_snd.comp measurable_snd))
            (measurable_coe_real_ereal.comp (measurable_fst.comp measurable_snd))) measurable_const measurable_const
        have Bell : ∀ N k m (s : Bool × ℝ × I) (a : Bool),
            (((P.mdp N).r k (s, a) : ℝ) : EReal) + MDPFinance.Bellman.erealIntegral ((P.mdp N).Q k (s, a)) (Wf m)
              ≤ Wf (m+1) s ∧ (a = thr m s → Wf (m+1) s ≤
            (((P.mdp N).r k (s, a) : ℝ) : EReal) + MDPFinance.Bellman.erealIntegral ((P.mdp N).Q k (s, a)) (Wf m)) := by
          intro N k m s a
          rw [QE N k _ (hWfm m)]
          obtain ⟨b, x, i⟩ := s
          have hr : (P.mdp N).r k ((b, x, i), a) = if b = false then (if a = true then x else -P.c) else 0 := rfl
          rw [hr]
          cases b <;> cases a <;> simp only [hWf, hWs, hthr, ← hCm] <;> simp
          rw [hCm]; simp only [EReal.coe_neg]
          exact ⟨Or.inr le_rfl, fun h => ⟨h.le, le_rfl⟩⟩
        obtain ⟨U, hU⟩ : ∃ U : ℕ → Bool × ℝ × I → ENNReal, ∀ m s, U m s =
            if s.1 = false then ENNReal.ofReal s.2.1 + m * ENNReal.ofReal K else 0 := ⟨_, fun _ _ => rfl⟩
        have hUm : ∀ m, Measurable (U m) := fun m => by
          have : U m = fun s => if s.1 = false then ENNReal.ofReal s.2.1 + m * ENNReal.ofReal K else 0 :=
            funext (hU m)
          rw [this]
          exact Measurable.ite (measurable_fst (measurableSet_singleton false))
            ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).add measurable_const)
            measurable_const
        have hUfin : ∀ m s, U m s ≠ ⊤ := fun m s => by rw [hU]; split_ifs <;> finiteness
        have hWfU : ∀ m s, (Wf m s ⊔ 0).toENNReal ≤ U m s := fun m s => by
          rw [hWf, hU]; split_ifs
          · exact hWb _ _ _
          · simp
        have UBell : ∀ N k m (s : Bool × ℝ × I) (a : Bool),
            ENNReal.ofReal ((P.mdp N).r k (s, a)) + ∫⁻ y, U m y ∂((P.mdp N).Q k (s, a)) ≤ U (m+1) s := by
          intro N k m s a
          rw [Qint N k _ (hUm m)]
          obtain ⟨b, x, i⟩ := s
          have hr : (P.mdp N).r k ((b, x, i), a) = if b = false then (if a = true then x else -P.c) else 0 := rfl
          rw [hr]
          cases b <;> cases a <;> simp only [hU] <;> simp
          calc ENNReal.ofReal (-P.c) + (∫⁻ z, ENNReal.ofReal z ∂(Qh i) + m * ENNReal.ofReal K)
              ≤ ENNReal.ofReal (-P.c) + (ENNReal.ofReal C + m * ENNReal.ofReal K) := by gcongr; exact hQhC i
            _ = (ENNReal.ofReal (-P.c) + ENNReal.ofReal C) + m * ENNReal.ofReal K := by ring
            _ ≤ ENNReal.ofReal K + m * ENNReal.ofReal K := by gcongr
            _ ≤ ENNReal.ofReal x + (m + 1) * ENNReal.ofReal K := by
                rw [add_mul, one_mul, add_comm (ENNReal.ofReal K)]; exact le_add_self
        have stepI : ∀ N m j (f : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool j → Bool) (hf : Measurable f)
            (v : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (j+1) → ENNReal), Measurable v → ∀ h,
            ∫⁻ y, v y ∂(BauerleRiederMDP.FiniteHorizon.stepKernel (P.mdp N) m j f hf h) =
              ∫⁻ y, v (h, f h, y) ∂((P.mdp N).Q m (MDPFinance.Bellman.histState j h, f h)) := by
          intro N m j f hf v hv h
          haveI : IsSFiniteKernel ((P.mdp N).Q m) := by
            simp only [BayesStopping.mdp]; infer_instance
          have hφ : Measurable (fun p : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool j × (Bool × ℝ × I) =>
              ((p.1, f p.1, p.2) : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (j+1))) :=
            measurable_fst.prodMk ((hf.comp measurable_fst).prodMk measurable_snd)
          have hg : Measurable (fun h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool j =>
              (MDPFinance.Bellman.histState j h, f h)) :=
            (MDPFinance.Bellman.measurable_histState j).prodMk hf
          have e1 : ∫⁻ y, v y ∂(BauerleRiederMDP.FiniteHorizon.stepKernel (P.mdp N) m j f hf h) =
              ∫⁻ p, v ((p.1, f p.1, p.2) : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (j+1))
                ∂((Kernel.id ×ₖ ((P.mdp N).Q m).comap _ hg) h) := Kernel.lintegral_map _ hφ h hv
          rw [e1, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply]
          exact lintegral_map (hv.comp hφ) measurable_prodMk_left
        have hrm : ∀ N k, Measurable ((P.mdp N).r k) := fun N k => (P.mdp (k+1)).hr_meas k (Nat.lt_succ_self k)
        have hpR : ∀ N k, Measurable (BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 k) := by
          intro N k
          induction k with
          | zero => exact measurable_const
          | succ k ih =>
            exact ((ih.comp measurable_fst).add ((hrm N (0 + k)).comp
              (((MDPFinance.Bellman.measurable_histState (0 + k)).comp measurable_fst).prodMk
                (measurable_fst.comp measurable_snd)))).add measurable_const
        have hca : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (c : ENNReal)
            (f : α → ENNReal), Measurable f → ∫⁻ y, (c + f y) ∂μ = c + ∫⁻ y, f y ∂μ := by
          intro α _ μ _ c f hf
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        have chainU : ∀ N (π : BauerleRiederMDP.FiniteHorizon.Policy (P.mdp N)) j, j ≤ N → ∀ s,
            ∫⁻ h, (ENNReal.ofReal (BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h)
              + U (N - j) (MDPFinance.Bellman.histState (0+j) h))
              ∂(BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) j s) ≤ U N s := by
          intro N π j
          induction j with
          | zero =>
            intro _ s
            simp only [BauerleRiederMDP.FiniteHorizon.pathKernel, BauerleRiederMDP.FiniteHorizon.pathReward,
              Kernel.id_apply, ENNReal.ofReal_zero, zero_add, Nat.sub_zero]
            exact (lintegral_dirac' _ ((hUm N).comp (MDPFinance.Bellman.measurable_histState _))).le
          | succ j ih =>
            intro hj s
            have hk : 0 + j < N := by omega
            have hm : N - j = N - (j+1) + 1 := by omega
            have := (P.mdp N).hQ_prob (0 + j) hk
            simp only [BauerleRiederMDP.FiniteHorizon.pathKernel, dif_pos hk]
            refine (Kernel.lintegral_comp _ _ _ ((ENNReal.measurable_ofReal.comp (hpR N (j+1))).add
              ((hUm _).comp (MDPFinance.Bellman.measurable_histState _)))).trans_le
              (le_trans (lintegral_mono fun h => ?_) (ih (by omega) s))
            refine (stepI N (0+j) (0+j) _ _ _ ((ENNReal.measurable_ofReal.comp (hpR N (j+1))).add
              ((hUm _).comp (MDPFinance.Bellman.measurable_histState _))) h).trans_le ?_
            set a := (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h
            have e : ∀ y, BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 (j+1)
                ((h, a, y) : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + (j+1))) =
                BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h, a) := fun y => by
              simp [BauerleRiederMDP.FiniteHorizon.pathReward]
            have eHS : ∀ y, MDPFinance.Bellman.histState (0+(j+1))
                ((h, a, y) : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + (j+1))) = y := fun y => rfl
            calc _ = ∫⁻ y, (ENNReal.ofReal (BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h, a)) + U (N - (j+1)) y)
                  ∂((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h, a)) := by
                  apply lintegral_congr; intro y
                  exact congrArg₂ (· + ·) (congrArg ENNReal.ofReal (e y)) (congrArg (U (N - (j+1))) (eHS y))
              _ ≤ ∫⁻ y, (ENNReal.ofReal (BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h)
                  + (ENNReal.ofReal ((P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h, a)) + U (N - (j+1)) y))
                  ∂((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h, a)) := by
                  apply lintegral_mono; intro y; beta_reduce; rw [← add_assoc]; gcongr; exact ENNReal.ofReal_add_le
              _ = ENNReal.ofReal (BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h)
                  + (ENNReal.ofReal ((P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h, a)) +
                    ∫⁻ y, U (N - (j+1)) y ∂((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h, a))) := by
                  rw [hca _ _ (fun y => _ + U (N - (j+1)) y) ((hUm _).const_add _), hca _ _ _ (hUm _)]
              _ ≤ _ := by rw [hm]; gcongr; exact UBell N (0+j) (N - (j+1)) _ a
        have stepE : ∀ N m j (f : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool j → Bool) (hf : Measurable f)
            (v : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (j+1) → EReal), Measurable v → ∀ h,
            MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.stepKernel (P.mdp N) m j f hf h) v =
              MDPFinance.Bellman.erealIntegral ((P.mdp N).Q m (MDPFinance.Bellman.histState j h, f h))
                (fun y => v (h, f h, y)) := by
          intro N m j f hf v hv h
          unfold MDPFinance.Bellman.erealIntegral
          rw [stepI N m j f hf _ (pmeas v hv).1 h, stepI N m j f hf _ (pmeas v hv).2 h]
        have eR : ∀ N j (h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + j)) (a : Bool) (y : Bool × ℝ × I),
            BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 (j+1)
                ((h, a, y) : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + (j+1))) =
                BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h, a) := by
          intros; simp [BauerleRiederMDP.FiniteHorizon.pathReward]
        have chainW : ∀ N (π : BauerleRiederMDP.FiniteHorizon.Policy (P.mdp N)) j, j ≤ N → ∀ s,
            MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) j s)
              (fun h => ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h : ℝ) : EReal)
                + Wf (N - j) (MDPFinance.Bellman.histState (0+j) h)) ≤ Wf N s ∧
            ((∀ (n : Fin N) s, π.1 n s = thr (N - n - 1) s) → Wf N s ≤
              MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) j s)
              (fun h => ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h : ℝ) : EReal)
                + Wf (N - j) (MDPFinance.Bellman.histState (0+j) h))) := by
          intro N π j
          induction j with
          | zero =>
            intro _ s
            simp only [BauerleRiederMDP.FiniteHorizon.pathKernel, BauerleRiederMDP.FiniteHorizon.pathReward,
              Kernel.id_apply, EReal.coe_zero, zero_add, Nat.sub_zero]
            have := E7 (α := MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0+0)) s
              (fun h => Wf N (MDPFinance.Bellman.histState (0+0) h))
              ((hWfm N).comp (MDPFinance.Bellman.measurable_histState _))
            exact ⟨this.le, fun _ => this.ge⟩
          | succ j ih =>
            intro hj s
            have hk : 0 + j < N := by omega
            have hm : N - j = N - (j+1) + 1 := by omega
            have := (P.mdp N).hQ_prob (0 + j) hk
            have hU' := chainU N π (j+1) hj s
            simp only [BauerleRiederMDP.FiniteHorizon.pathKernel, dif_pos hk] at hU' ⊢
            have hF : Measurable (fun h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + (j+1)) =>
                ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 (j+1) h : ℝ) : EReal)
                + Wf (N - (j+1)) (MDPFinance.Bellman.histState (0+(j+1)) h)) :=
              (measurable_coe_real_ereal.comp (hpR N (j+1))).add
                ((hWfm _).comp (MDPFinance.Bellman.measurable_histState _))
            obtain ⟨c1, c2⟩ := E5 (BauerleRiederMDP.FiniteHorizon.stepKernel (P.mdp N)
                (0+j) (0+j) (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).2)
              (BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) j) s _ hF
            have inner : ∀ h, MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.stepKernel (P.mdp N)
                (0+j) (0+j) (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).2 h)
                (fun h => ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 (j+1) h : ℝ) : EReal)
                + Wf (N - (j+1)) (MDPFinance.Bellman.histState (0+(j+1)) h)) =
                (((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h) : ℝ) : EReal) +
                MDPFinance.Bellman.erealIntegral ((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h)) (Wf (N - (j+1)))) := by
              intro h
              refine (stepE N (0+j) (0+j) _ _ _ hF h).trans ?_
              rw [← E6 _ _ _ (hWfm _)]
              congr 1; funext y
              exact congrArg₂ (· + ·) (congrArg (fun t : ℝ => (t : EReal)) (eR N j h _ y)) rfl
            have pw1 : ∀ h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + j),
                (((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h) : ℝ) : EReal) +
                MDPFinance.Bellman.erealIntegral ((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h)) (Wf (N - (j+1))))
                ≤ ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h : ℝ) : EReal)
                  + Wf (N - j) (MDPFinance.Bellman.histState (0+j) h) := by
              intro h
              rw [EReal.coe_add, add_assoc, hm]
              exact add_le_add le_rfl (Bell N (0+j) (N - (j+1)) _ _).1
            refine ⟨?_, ?_⟩
            · refine c1.trans ?_
              exact (E4 _ _ _ (Filter.Eventually.of_forall fun h => (inner h).trans_le (pw1 h))).trans
                (ih (by omega) s).1
            · intro hthr'
              have pw2 : ∀ h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + j),
                  ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h : ℝ) : EReal)
                  + Wf (N - j) (MDPFinance.Bellman.histState (0+j) h) ≤
                  (((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 j h +
                  (P.mdp N).r (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h) : ℝ) : EReal) +
                MDPFinance.Bellman.erealIntegral ((P.mdp N).Q (0+j) (MDPFinance.Bellman.histState (0+j) h,
                    (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h)) (Wf (N - (j+1)))) := by
                intro h
                rw [EReal.coe_add, add_assoc, hm]
                refine add_le_add le_rfl ((Bell N (0+j) (N - (j+1)) _ _).2 ?_)
                have e1 : (BauerleRiederMDP.FiniteHorizon.markovRule π 0 j hk).1 h =
                    π.1 ⟨0 + j, hk⟩ (MDPFinance.Bellman.histState (0 + j) h) := rfl
                rw [e1, hthr']
                congr 1
                simp only []
                omega
              refine ((ih (by omega) s).2 hthr').trans ?_
              refine (E4 _ _ _ (Filter.Eventually.of_forall fun h => (pw2 h).trans (inner h).ge)).trans ?_
              refine c2 (ne_top_of_le_ne_top (hUfin N s) (le_trans (lintegral_mono fun h' => ?_) hU'))
              beta_reduce
              rw [tmax]
              refine EReal.toENNReal_add_le.trans ?_
              rw [tr]
              gcongr
              rw [← tmax]
              exact hWfU _ _
        have pRg : ∀ N k (h : MDPFinance.Bellman.Hist (Bool × ℝ × I) Bool (0 + k)),
            BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (P.mdp N).g 0 0 k h =
            BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 k h +
              (P.mdp N).g (MDPFinance.Bellman.histState (0 + k) h) := by
          intro N k h
          cases k with
          | zero => simp [BauerleRiederMDP.FiniteHorizon.pathReward]
          | succ k =>
            rcases h with ⟨h1, a, y⟩
            simp [BauerleRiederMDP.FiniteHorizon.pathReward]
            rfl
        have gW : ∀ N s, (((P.mdp N).g s : ℝ) : EReal) = Wf 0 s := by
          intro N s
          rw [hWf, hW0]
          show (((if s.1 = false then s.2.1 else 0 : ℝ)) : EReal) = _
          split_ifs <;> simp
        have hJW : ∀ N x i, P.J N x i = W N x i := by
          intro N x i
          have hWN : Wf N (false, x, i) = W N x i := by rw [hWf]; rfl
          have hV : ∀ π : BauerleRiederMDP.FiniteHorizon.Policy (P.mdp N),
              BauerleRiederMDP.FiniteHorizon.Vpi (P.mdp N) π 0 (false, x, i) =
              MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) N (false, x, i))
              (fun h => ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (fun _ => 0) 0 0 N h : ℝ) : EReal)
                + Wf (N - N) (MDPFinance.Bellman.histState (0+N) h)) := by
            intro π
            show MDPFinance.Bellman.erealIntegral (BauerleRiederMDP.FiniteHorizon.pathKernel (P.mdp N) 0 0
                (BauerleRiederMDP.FiniteHorizon.markovRule π 0) N (false, x, i))
              (fun h => ((BauerleRiederMDP.FiniteHorizon.pathReward (P.mdp N).r (P.mdp N).g 0 0 N h : ℝ) : EReal)) = _
            congr 1; funext h
            rw [Nat.sub_self, pRg, EReal.coe_add, gW]
          unfold BayesStopping.J BauerleRiederMDP.FiniteHorizon.V
          apply le_antisymm
          · apply iSup_le; intro π; rw [hV π, ← hWN]; exact (chainW N π N le_rfl _).1
          · let πs : BauerleRiederMDP.FiniteHorizon.Policy (P.mdp N) :=
              ⟨fun n s => thr (N - n - 1) s, fun n => ⟨hthrm _, fun _ => Set.mem_univ _⟩⟩
            refine le_trans ?_ (le_iSup _ πs)
            rw [hV, ← hWN]
            exact (chainW N πs N le_rfl _).2 (fun n s => rfl)
        have pat : ∀ u v a b : ENNReal, u ≤ v → a ≤ b → v * a + u * b ≤ v * b + u * a := by
          intro u v a b huv hab
          obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hab
          calc v * a + u * (a + d) = v * a + u * a + u * d := by ring
            _ ≤ v * a + u * a + v * d := by gcongr
            _ = v * (a + d) + u * a := by ring
        have LRint : ∀ {α : Type} [MeasurableSpace α] (dom : Measure α) [SigmaFinite dom]
            (f g φ : α → ENNReal), Measurable f → Measurable g → Measurable φ →
            IsProbabilityMeasure (dom.withDensity f) → IsProbabilityMeasure (dom.withDensity g) →
            (∀ s t, (φ s ≤ φ t ∧ f t * g s ≤ f s * g t) ∨ (φ t ≤ φ s ∧ f s * g t ≤ f t * g s)) →
            ∫⁻ x, φ x ∂(dom.withDensity f) ≤ ∫⁻ x, φ x ∂(dom.withDensity g) := by
          intro α _ dom _ f g φ hf hg hφ hpf hpg H
          have h1f : ∫⁻ x, f x ∂dom = 1 := by
            have := hpf.measure_univ; rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
          have h1g : ∫⁻ x, g x ∂dom = 1 := by
            have := hpg.measure_univ; rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
          rw [lintegral_withDensity_eq_lintegral_mul _ hf hφ, lintegral_withDensity_eq_lintegral_mul _ hg hφ]
          set L := ∫⁻ p : α × α, φ p.1 * f p.1 * g p.2 ∂(dom.prod dom) with hL
          set R := ∫⁻ p : α × α, φ p.1 * f p.2 * g p.1 ∂(dom.prod dom) with hR
          have hLe : ∫⁻ x, (f * φ) x ∂dom = L := by
            rw [hL, lintegral_prod _ (by fun_prop)]
            simp only [Pi.mul_apply]
            congr 1; ext t
            rw [lintegral_const_mul _ hg, h1g, mul_one, mul_comm]
          have hRe : ∫⁻ x, (g * φ) x ∂dom = R := by
            rw [hR, lintegral_prod _ (by fun_prop)]
            simp only [Pi.mul_apply]
            congr 1; ext t
            rw [show (fun y => φ t * f y * g t) = fun y => (φ t * g t) * f y from funext fun y => by ring,
              lintegral_const_mul _ hf, h1f]
            ring
          have hLs : L = ∫⁻ p : α × α, φ p.2 * f p.2 * g p.1 ∂(dom.prod dom) := by
            rw [hL, ← lintegral_prod_swap]; rfl
          have hRs : R = ∫⁻ p : α × α, φ p.2 * f p.1 * g p.2 ∂(dom.prod dom) := by
            rw [hR, ← lintegral_prod_swap]; rfl
          have key : L + L ≤ R + R := by
            calc L + L = ∫⁻ p : α × α, (φ p.1 * f p.1 * g p.2 + φ p.2 * f p.2 * g p.1) ∂(dom.prod dom) := by
                  rw [lintegral_add_left (by fun_prop)]; rw [← hLs]
              _ ≤ ∫⁻ p : α × α, (φ p.1 * f p.2 * g p.1 + φ p.2 * f p.1 * g p.2) ∂(dom.prod dom) := by
                  apply lintegral_mono; intro p
                  rcases H p.2 p.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have := pat (φ p.2) (φ p.1) (f p.1 * g p.2) (f p.2 * g p.1) h1 h2
                    calc φ p.1 * f p.1 * g p.2 + φ p.2 * f p.2 * g p.1
                        = φ p.1 * (f p.1 * g p.2) + φ p.2 * (f p.2 * g p.1) := by ring
                      _ ≤ φ p.1 * (f p.2 * g p.1) + φ p.2 * (f p.1 * g p.2) := this
                      _ = _ := by ring
                  · have := pat (φ p.1) (φ p.2) (f p.2 * g p.1) (f p.1 * g p.2) h1 h2
                    calc φ p.1 * f p.1 * g p.2 + φ p.2 * f p.2 * g p.1
                        = φ p.2 * (f p.2 * g p.1) + φ p.1 * (f p.1 * g p.2) := by ring
                      _ ≤ φ p.2 * (f p.1 * g p.2) + φ p.1 * (f p.2 * g p.1) := this
                      _ = _ := by ring
              _ = R + R := by rw [lintegral_add_left (by fun_prop)]; rw [← hRs]
          rw [hLe, hRe]
          by_contra hc; push Not at hc
          exact absurd key (not_le.mpr (ENNReal.add_lt_add hc hc))

        have GLm : ∀ {α : Type} [MeasurableSpace α] [LinearOrder α] (dom : Measure α) [SigmaFinite dom]
            (f g φ : α → ENNReal), Measurable f → Measurable g → Measurable φ →
            IsProbabilityMeasure (dom.withDensity f) → IsProbabilityMeasure (dom.withDensity g) →
            (∀ s t, s ≤ t → f t * g s ≤ f s * g t) →
            (Monotone φ → ∫⁻ x, φ x ∂(dom.withDensity f) ≤ ∫⁻ x, φ x ∂(dom.withDensity g)) ∧
            (Antitone φ → ∫⁻ x, φ x ∂(dom.withDensity g) ≤ ∫⁻ x, φ x ∂(dom.withDensity f)) := by
          intro α _ _ dom _ f g φ hf hg hφ hpf hpg hLR
          refine ⟨fun hm => LRint dom f g φ hf hg hφ hpf hpg fun s t => ?_,
            fun ha => LRint dom g f φ hg hf hφ hpg hpf fun s t => ?_⟩
          · rcases le_total s t with h | h
            · exact Or.inl ⟨hm h, hLR s t h⟩
            · exact Or.inr ⟨hm h, hLR t s h⟩
          · rcases le_total s t with h | h
            · exact Or.inr ⟨ha h, by rw [mul_comm (g s), mul_comm (g t)]; exact hLR s t h⟩
            · exact Or.inl ⟨ha h, by rw [mul_comm (g t), mul_comm (g s)]; exact hLR t s h⟩
        have hqm : ∀ z, Measurable (fun θ => P.q z θ) := fun z =>
          P.q_meas.comp (measurable_const.prodMk measurable_id)
        have hqm' : ∀ θ, Measurable (fun z => P.q z θ) := fun θ =>
          P.q_meas.comp (measurable_id.prodMk measurable_const)
        have ST : ∀ i i', LROrder (P.muhat i) (P.muhat i') → ∀ φ : ℝ → ENNReal, Measurable φ →
            (Monotone φ → ∫⁻ z, φ z ∂(Qh i) ≤ ∫⁻ z, φ z ∂(Qh i')) ∧
            (Antitone φ → ∫⁻ z, φ z ∂(Qh i') ≤ ∫⁻ z, φ z ∂(Qh i)) := by
          intro i i' hLR φ hφ
          obtain ⟨dom, f, g, hdom, hf, hg, hμ, hν, hfg⟩ := hLR
          have hQk : ∀ θ θ' : SΘ, θ ≤ θ' →
              (Monotone φ → ∫⁻ z, φ z ∂(P.Qk θ) ≤ ∫⁻ z, φ z ∂(P.Qk θ')) ∧
              (Antitone φ → ∫⁻ z, φ z ∂(P.Qk θ') ≤ ∫⁻ z, φ z ∂(P.Qk θ)) := by
            intro θ θ' hθ
            haveI := P.lam_sigmaFinite
            have h1 := P.Qk_eq θ; have h2 := P.Qk_eq θ'
            have hp1 : IsProbabilityMeasure (P.lam.withDensity fun z => P.q z θ) := h1 ▸ inferInstance
            have hp2 : IsProbabilityMeasure (P.lam.withDensity fun z => P.q z θ') := h2 ▸ inferInstance
            rw [h1, h2]
            exact GLm P.lam _ _ φ (hqm' θ) (hqm' θ') hφ hp1 hp2 fun s t hst => by
              have := hMTP2 s t θ θ' hst hθ
              rw [mul_comm (P.q t θ)]; exact this
          have hψ : Measurable (fun θ => ∫⁻ z, φ z ∂(P.Qk θ)) := hφ.lintegral_kernel
          have hp1 : IsProbabilityMeasure (dom.withDensity f) := hμ ▸ inferInstance
          have hp2 : IsProbabilityMeasure (dom.withDensity g) := hν ▸ inferInstance
          rw [hQh, Kernel.lintegral_comp _ _ _ hφ, Kernel.lintegral_comp _ _ _ hφ, hμ, hν]
          refine ⟨fun hm => (GLm dom f g _ hf hg hψ hp1 hp2 hfg).1 fun θ θ' hθ => (hQk θ θ' hθ).1 hm,
            fun ha => (GLm dom f g _ hf hg hψ hp1 hp2 hfg).2 fun θ θ' hθ => (hQk θ θ' hθ).2 ha⟩
        have postLR : ∀ (i i' : I) (z z' : ℝ), LROrder (P.muhat i) (P.muhat i') → z ≤ z' →
            P.muhat (P.Phihat (i, z)) = (∫⁻ θ, P.q z θ ∂(P.muhat i))⁻¹ • (P.muhat i).withDensity (fun θ => P.q z θ) →
            P.muhat (P.Phihat (i', z')) = (∫⁻ θ, P.q z' θ ∂(P.muhat i'))⁻¹ • (P.muhat i').withDensity (fun θ => P.q z' θ) →
            LROrder (P.muhat (P.Phihat (i, z))) (P.muhat (P.Phihat (i', z'))) := by
          intro i i' z z' hLR hzz h1 h2
          obtain ⟨dom, f, g, hdom, hf, hg, hμ, hν, hfg⟩ := hLR
          set k := (∫⁻ θ, P.q z θ ∂(P.muhat i))⁻¹
          set k' := (∫⁻ θ, P.q z' θ ∂(P.muhat i'))⁻¹
          refine ⟨dom, fun θ => k * (f θ * P.q z θ), fun θ => k' * (g θ * P.q z' θ), hdom,
            measurable_const.mul (hf.mul (hqm z)), measurable_const.mul (hg.mul (hqm z')), ?_, ?_, ?_⟩
          · rw [h1, hμ, ← withDensity_mul _ hf (hqm z), ← withDensity_smul _ (hf.mul (hqm z))]; rfl
          · rw [h2, hν, ← withDensity_mul _ hg (hqm z'), ← withDensity_smul _ (hg.mul (hqm z'))]; rfl
          · intro s t hst
            have a1 := hfg s t hst
            have a2 := hMTP2 z z' s t hzz hst
            calc k * (f t * P.q z t) * (k' * (g s * P.q z' s))
                = (k * k') * ((f t * g s) * (P.q z t * P.q z' s)) := by ring
              _ ≤ (k * k') * ((f s * g t) * (P.q z s * P.q z' t)) := by gcongr
              _ = k * (f s * P.q z s) * (k' * (g t * P.q z' t)) := by ring
        have Cmono : ∀ m, (∀ x x' j j', x ≤ x' → LROrder (P.muhat j) (P.muhat j') → W m x j ≤ W m x' j') →
            ∀ i i', LROrder (P.muhat i) (P.muhat i') →
            MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z))) ≤
              MDPFinance.Bellman.erealIntegral (Qh i') (fun z => W m z (P.Phihat (i', z))) := by
          intro m IH i i' hLR
          have hb := P.bayes i
          have hb' := P.bayes i'
          let B : ℝ → Prop := fun z => P.muhat (P.Phihat (i, z)) =
            (∫⁻ θ, P.q z θ ∂(P.muhat i))⁻¹ • (P.muhat i).withDensity (fun θ => P.q z θ)
          let G : ℝ → EReal := fun z => ⨆ (z₀ : ℝ) (_ : B z₀ ∧ z₀ ≤ z), W m z₀ (P.Phihat (i, z₀))
          have hGm : Monotone G := fun z z' hzz => iSup₂_le fun z₀ hz₀ =>
            le_iSup₂_of_le (f := fun (z₁ : ℝ) (_ : B z₁ ∧ z₁ ≤ z') => W m z₁ (P.Phihat (i, z₁))) z₀
              ⟨hz₀.1, hz₀.2.trans hzz⟩ le_rfl
          have hGmeas : Measurable G := hGm.measurable
          have s1 : MDPFinance.Bellman.erealIntegral (Qh i) (fun z => W m z (P.Phihat (i, z))) ≤
              MDPFinance.Bellman.erealIntegral (Qh i) G := by
            apply E4
            filter_upwards [hb] with z hz
            exact le_iSup₂_of_le (f := fun (z₁ : ℝ) (_ : B z₁ ∧ z₁ ≤ z) => W m z₁ (P.Phihat (i, z₁))) z
              ⟨hz, le_rfl⟩ le_rfl
          have s3 : MDPFinance.Bellman.erealIntegral (Qh i') G ≤
              MDPFinance.Bellman.erealIntegral (Qh i') (fun z => W m z (P.Phihat (i', z))) := by
            apply E4
            filter_upwards [hb'] with z hz
            exact iSup₂_le fun z₀ hz₀ => IH z₀ z _ _ hz₀.2 (postLR i i' z₀ z hLR hz₀.2 hz₀.1 hz)
          have s2 : MDPFinance.Bellman.erealIntegral (Qh i) G ≤ MDPFinance.Bellman.erealIntegral (Qh i') G := by
            unfold MDPFinance.Bellman.erealIntegral
            apply add_le_add
            · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((ST i i' hLR _ (pmeas G hGmeas).1).1
                fun a b hab => EReal.toENNReal_le_toENNReal (max_le_max (hGm hab) le_rfl))
            · exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
                ((ST i i' hLR _ (pmeas G hGmeas).2).2 fun a b hab => EReal.toENNReal_le_toENNReal
                  (max_le_max (EReal.neg_le_neg_iff.mpr (hGm hab)) le_rfl)))
          exact s1.trans (s2.trans s3)
        have Wmono : ∀ m x x' j j', x ≤ x' → LROrder (P.muhat j) (P.muhat j') → W m x j ≤ W m x' j' := by
          intro m
          induction m with
          | zero => intro x x' j j' hx _; rw [hW0, hW0]; exact_mod_cast hx
          | succ m ih =>
            intro x x' j j' hx hLR
            rw [hWs, hWs]
            exact max_le_max (by exact_mod_cast hx) (add_le_add le_rfl (Cmono m ih j j' hLR))
        refine ⟨fun n x x' i i' hx hLR => ?_, fun n hn i i' hLR => ?_⟩
        · rw [hJW, hJW]; exact Wmono n x x' i i' hx hLR
        · unfold BayesStopping.cThr
          simp only [hJW]
          exact add_le_add le_rfl (Cmono (n-1) (Wmono (n-1)) i i' hLR)
