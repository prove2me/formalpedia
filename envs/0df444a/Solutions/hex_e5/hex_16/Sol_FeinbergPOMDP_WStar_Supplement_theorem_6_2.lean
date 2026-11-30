-- Prove2me | solution 1 for FeinbergPOMDP.WStar.Supplement.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:46.842934+00:00
-- url     : https://prove2.me/submissions/d981b36f-37f5-47ae-b117-7ab1edccf35c

import Mathlib
import Definitions.hex_f7.hex_3e.Def_FeinbergPOMDP_WStar_Model
import Definitions.hex_95.hex_63.Def_FeinbergPOMDP_WStar_Supplement_MDPValues

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter FeinbergPOMDP.WStar

open FeinbergPOMDP
open FeinbergPOMDP.WStar
open FeinbergPOMDP.WStar.Supplement

/-- Feinberg, Kasyanov, Zgurovsky, arXiv:1401.2168v2, **Theorem 6.2** (p. 23; proof pp. 23–24): if
`c : 𝕏 × 𝔸 → ℝ ∪ {+∞}` is inf-compact on `𝕏 × 𝔸`, then `c̄(z, a) = ∫ c(x, a) z(dx)` (3.8) is
inf-compact on `ℙ(𝕏) × 𝔸` (with the topology of weak convergence on `ℙ(𝕏)`).

Formalization Note. `𝕏, 𝔸` are separable metrizable spaces with their Borel σ-algebras (Borel
subsets of Polish spaces are such spaces). The Borel cost is written `c(x, a) = lower + f x a` with
`lower : ℝ`, `f : 𝕏 → 𝔸 → [0, ∞]`; an inf-compact function is bounded below (p. 23), so every
inf-compact Borel cost has this form, and `c̄(z, a) = lower + beliefCost f z a`. Inf-compactness
(`InfCompact`) means that every level set `{c ≤ λ}`, `λ ∈ ℝ`, is compact. -/
theorem solution {X A : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (lower : ℝ) (f : X → A → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hc : InfCompact (fun p : X × A => (lower : EReal) + (f p.1 p.2 : EReal))) :
    InfCompact (fun p : ProbabilityMeasure X × A =>
      (lower : EReal) + (beliefCost f p.1 p.2 : EReal)) := by
        have key : ∀ (b : ℝ≥0∞) (l : ℝ),
            ((lower : EReal) + (b : EReal) ≤ (l : EReal)) ↔ (lower ≤ l ∧ b ≤ ENNReal.ofReal (l - lower)) := by
          intro b l
          induction b using ENNReal.recTopCoe with
          | top =>
            simp only [EReal.coe_ennreal_top, EReal.coe_add_top, top_le_iff, EReal.coe_ne_top,
              ENNReal.ofReal_ne_top, and_false]
          | coe r =>
            have hr : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := EReal.coe_nnreal_eq_coe_real r
            rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff]
            constructor
            · intro h
              have h0 : (0:ℝ) ≤ r := r.2
              refine ⟨by linarith, ?_⟩
              rw [ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by linarith)]
              simp; linarith
            · rintro ⟨h1, h2⟩
              rw [ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by linarith)] at h2
              simp at h2; linarith
        set F : X × A → ℝ≥0∞ := Function.uncurry f with hFdef
        have hFm : Measurable F := hf
        have hL : ∀ s : ℝ, 0 ≤ s → IsCompact {p : X × A | F p ≤ ENNReal.ofReal s} := by
          intro s hs
          have h := hc (lower + s)
          convert h using 1
          ext p
          simp only [Set.mem_ofPred_eq]
          rw [key]
          simp only [add_sub_cancel_left, F]
          constructor
          · intro h; exact ⟨by linarith, h⟩
          · intro h; exact h.2
        have hopen : ∀ s : ℝ, 0 ≤ s → IsOpen {p : X × A | ENNReal.ofReal s < F p} := by
          intro s hs
          have : {p : X × A | ENNReal.ofReal s < F p} = {p : X × A | F p ≤ ENNReal.ofReal s}ᶜ := by
            ext p; simp
          rw [this]
          exact (hL s hs).isClosed.isOpen_compl
        -- integral against the product with a Dirac
        have hint : ∀ p : ProbabilityMeasure X × A,
            ∫⁻ q, F q ∂((p.1.prod (diracProba p.2) : ProbabilityMeasure (X × A)) : Measure (X × A))
              = beliefCost f p.1 p.2 := by
          intro p
          rw [ProbabilityMeasure.toMeasure_prod, lintegral_prod _ hFm.aemeasurable]
          unfold beliefCost
          apply lintegral_congr
          intro x
          have : ((diracProba p.2 : ProbabilityMeasure A) : Measure A) = Measure.dirac p.2 := rfl
          rw [this]
          exact lintegral_dirac' p.2 (f := fun y => F (x, y)) (hFm.comp measurable_prodMk_left)
        intro l
        by_cases hl : lower ≤ l
        swap
        · have : {u : ProbabilityMeasure X × A | (lower : EReal) + (beliefCost f u.1 u.2 : EReal) ≤ l} = ∅ := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rw [key]
            exact fun h => hl h.1
          rw [this]; exact isCompact_empty
        set t := l - lower with ht
        have ht0 : 0 ≤ t := by linarith
        have hset : {u : ProbabilityMeasure X × A | (lower : EReal) + (beliefCost f u.1 u.2 : EReal) ≤ l}
            = {u : ProbabilityMeasure X × A | beliefCost f u.1 u.2 ≤ ENNReal.ofReal t} := by
          ext u
          simp only [Set.mem_ofPred_eq]
          rw [key]
          exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
        rw [hset]
        set T := ENNReal.ofReal t with hT
        set Kn : ℕ → Set X := fun n => Prod.fst '' {p : X × A | F p ≤ ENNReal.ofReal ((n:ℝ) + 1)} with hKn
        set KA : Set A := Prod.snd '' {p : X × A | F p ≤ ENNReal.ofReal (t + 1)} with hKA
        set u : ℕ → ℝ≥0 := fun n => t.toNNReal / ((n : ℝ≥0) + 1) with hu
        have hKnc : ∀ n, IsCompact (Kn n) := fun n => (hL _ (by positivity)).image continuous_fst
        have hKAc : IsCompact KA := (hL _ (by linarith)).image continuous_snd
        have hu0 : Tendsto u atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]
          have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (t.toNNReal : ℝ))
          simpa [u] using this
        set S : Set (ProbabilityMeasure X) := {μ | ∀ n : ℕ, μ (Kn n)ᶜ ≤ u n} with hS
        have hSc : IsCompact S :=
          isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu0 hKnc (Or.inl inferInstance)
        have hsub : {u : ProbabilityMeasure X × A | beliefCost f u.1 u.2 ≤ T} ⊆ S ×ˢ KA := by
          intro q hq
          have hq' : ∫⁻ x, F (x, q.2) ∂(q.1 : Measure X) ≤ T := hq
          have hmx : Measurable (fun x => F (x, q.2)) := hFm.comp measurable_prodMk_right
          constructor
          · intro n
            have h1 : (q.1 : Measure X) (Kn n)ᶜ ≤
                (q.1 : Measure X) {x | ENNReal.ofReal ((n:ℝ) + 1) ≤ F (x, q.2)} := by
              apply measure_mono
              intro x hx
              by_contra h
              have h' : F (x, q.2) < ENNReal.ofReal ((n:ℝ) + 1) := not_le.1 h
              exact hx ⟨(x, q.2), h'.le, rfl⟩
            have h2 := meas_ge_le_lintegral_div (μ := (q.1 : Measure X)) hmx.aemeasurable
              (ε := ENNReal.ofReal ((n:ℝ) + 1)) (by positivity) ENNReal.ofReal_ne_top
            have h3 := ENNReal.div_le_div_right hq' (ENNReal.ofReal ((n:ℝ) + 1))
            have h4 : ((u n : ℝ≥0) : ℝ≥0∞) = T / ENNReal.ofReal ((n:ℝ) + 1) := by
              simp only [u, T]
              rw [ENNReal.coe_div (by positivity)]
              congr 1
              rw [ENNReal.ofReal_add (by positivity) zero_le_one]
              simp
            rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h4]
            exact h1.trans (h2.trans h3)
          · by_contra h
            have hlt : ∀ x, ENNReal.ofReal (t + 1) < F (x, q.2) := by
              intro x
              by_contra h'
              exact h ⟨(x, q.2), not_lt.1 h', rfl⟩
            have h5 : ENNReal.ofReal (t + 1) ≤ T := by
              calc ENNReal.ofReal (t + 1) = ∫⁻ _x, ENNReal.ofReal (t + 1) ∂(q.1 : Measure X) := by
                    simp
                _ ≤ ∫⁻ x, F (x, q.2) ∂(q.1 : Measure X) := lintegral_mono (fun x => (hlt x).le)
                _ ≤ T := hq'
            rw [hT, ENNReal.ofReal_le_ofReal_iff ht0] at h5
            linarith
        have hclosed : IsClosed {u : ProbabilityMeasure X × A | beliefCost f u.1 u.2 ≤ T} := by
          apply IsSeqClosed.isClosed
          intro qs q hqs hlim
          set μs : ℕ → ProbabilityMeasure (X × A) := fun n => (qs n).1.prod (diracProba (qs n).2) with hμs
          set μ : ProbabilityMeasure (X × A) := q.1.prod (diracProba q.2) with hμ
          have hμt : Tendsto μs atTop (𝓝 μ) := by
            have h1 : Tendsto (fun n => ((qs n).1, diracProba (qs n).2)) atTop (𝓝 (q.1, diracProba q.2)) :=
              ((continuous_fst.tendsto q).comp hlim).prodMk_nhds
                ((continuous_diracProba.tendsto q.2).comp ((continuous_snd.tendsto q).comp hlim))
            exact ((ProbabilityMeasure.continuous_prod).tendsto _).comp h1
          have hbound : ∀ n, ∫⁻ p, F p ∂(μs n : Measure (X × A)) ≤ T :=
            fun n => (hint (qs n)).trans_le (hqs n)
          show beliefCost f q.1 q.2 ≤ T
          rw [← hint q]
          have htr : ∀ k : ℕ, ∫⁻ p, min (F p) (k : ℝ≥0∞) ∂(μ : Measure (X × A)) ≤ T := by
            intro k
            set g : X × A → ℝ := fun p => (min (F p) (k:ℝ≥0∞)).toReal with hg
            have hgnn : ∀ p, 0 ≤ g p := fun p => ENNReal.toReal_nonneg
            have hgm : Measurable g := (hFm.min measurable_const).ennreal_toReal
            have hfin : ∀ p, min (F p) (k:ℝ≥0∞) ≠ ⊤ := fun p =>
              ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
            have hg_eq : ∀ p, ENNReal.ofReal (g p) = min (F p) k := fun p => ENNReal.ofReal_toReal (hfin p)
            have hgopen : ∀ s : ℝ, IsOpen {p | s < g p} := by
              intro s
              by_cases hs : s < 0
              · have : {p | s < g p} = Set.univ := by
                  ext p
                  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                  linarith [hgnn p]
                rw [this]; exact isOpen_univ
              · have hs : 0 ≤ s := not_lt.1 hs
                have : {p | s < g p} = {p | ENNReal.ofReal s < F p} ∩ {_p | ENNReal.ofReal s < (k:ℝ≥0∞)} := by
                  ext p
                  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, g]
                  rw [← ENNReal.ofReal_lt_iff_lt_toReal hs (hfin p), lt_min_iff]
                rw [this]; exact (hopen s hs).inter isOpen_const
            have hlay : ∀ ν : Measure (X × A),
                ∫⁻ p, min (F p) k ∂ν = ∫⁻ s in Set.Ioi 0, ν {p | s < g p} := by
              intro ν
              rw [← lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hgnn) hgm.aemeasurable]
              exact lintegral_congr (fun p => (hg_eq p).symm)
            calc ∫⁻ p, min (F p) k ∂(μ : Measure (X × A))
                = ∫⁻ s in Set.Ioi 0, (μ : Measure (X × A)) {p | s < g p} := hlay _
              _ ≤ ∫⁻ s in Set.Ioi 0, liminf (fun n => (μs n : Measure (X × A)) {p | s < g p}) atTop :=
                  lintegral_mono (fun s => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμt (hgopen s))
              _ ≤ liminf (fun n => ∫⁻ s in Set.Ioi 0, (μs n : Measure (X × A)) {p | s < g p}) atTop :=
                  lintegral_liminf_le (fun n => (Antitone.measurable
                    (fun s1 s2 h12 => measure_mono (fun p hp => lt_of_le_of_lt h12 hp))))
              _ ≤ T := by
                  apply liminf_le_of_frequently_le'
                  refine Frequently.of_forall (fun n => ?_)
                  rw [← hlay]
                  exact (lintegral_mono (fun p => min_le_left _ _)).trans (hbound n)
          have hsup : ∀ p, F p = ⨆ k : ℕ, min (F p) (k : ℝ≥0∞) := by
            intro p; rw [← inf_iSup_eq, ENNReal.iSup_natCast]; simp
          calc ∫⁻ p, F p ∂(μ : Measure (X × A))
              = ∫⁻ p, ⨆ k : ℕ, min (F p) (k : ℝ≥0∞) ∂(μ : Measure (X × A)) := lintegral_congr hsup
            _ = ⨆ k : ℕ, ∫⁻ p, min (F p) (k : ℝ≥0∞) ∂(μ : Measure (X × A)) :=
                lintegral_iSup (fun k => hFm.min measurable_const)
                  (fun i j hij p => min_le_min_left _ (by exact_mod_cast hij))
            _ ≤ T := iSup_le htr
        exact (hSc.prod hKAc).of_isClosed_subset hclosed hsub
