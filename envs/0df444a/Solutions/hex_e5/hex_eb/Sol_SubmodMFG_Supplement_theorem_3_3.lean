-- Prove2me | solution 1 for SubmodMFG.Supplement.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:49:22.481492+00:00
-- url     : https://prove2.me/submissions/a24d9961-d769-43d7-8de2-bd5981628945

import Mathlib
import Definitions.hex_f3.hex_1a.Def_SubmodMFG_Supplement_SubProb
import Definitions.hex_47.hex_93.Def_SubmodMFG_Supplement_DedekindOrder
import Definitions.hex_fb.hex_29.Def_SubmodMFG_Supplement_ConstrainedFlows

open MeasureTheory

open SubmodMFG
open SubmodMFG.Supplement

/-- **Theorem 3.3** — the lattice `𝓛` of constrained flows of sub-probability measures is
Dedekind super complete, and bounded directed subsets are exhausted by monotone sequences that
converge weakly `π`-a.e.
Dianetti, Ferrari, Fischer, Nendel, *A Unifying Framework for Submodular Mean Field Games*,
arXiv:2201.07850v1, §3, Theorem 3.3, p.10: "a) The lattice 𝓛 is Dedekind super complete.
b) If M ⊂ 𝓛 is a nonempty set, which is bounded above or below and directed upwards or
downwards, then there exist sequences (µ̄ⁿ)ₙ∈ℕ ⊂ M and (µ̲ⁿ)ₙ∈ℕ ⊂ M with µ̄ⁿ ≤_{L⁰st} µ̄ⁿ⁺¹ and
µ̲ⁿ ≥_{L⁰st} µ̲ⁿ⁺¹ for all n ∈ ℕ and µ̄ⁿ → sup M ∈ 𝓛 and µ̲ⁿ → inf M ∈ 𝓛 weakly π-a.e. as
n → ∞, respectively."

**Formalization Note.** Standing assumptions of §3 (p.9): `(S, 𝒮, π)` σ-finite, `(Lₙ)` Dedekind
σ-complete sublattices of `M≤1` (`IsSigmaSublattice`), `(Bₙ) ⊂ 𝒮` measurable. `𝓛` is
`constrainedFlows π Ln Bn` with the order of `L⁰_st`; sup and inf are `IsLUB`/`IsGLB` in `𝓛`.
"Bounded above … directed upwards" goes with `µ̄ⁿ → sup M`, "bounded below … directed downwards"
with `µ̲ⁿ → inf M` ("respectively"); directedness is `DirectedOn (· ≤ ·)` resp. `(· ≥ ·)` (for a
lattice, `x ∨ y ≤ z` iff `x ≤ z` and `y ≤ z`). Weak convergence is `WeakConv`, and "π-a.e." is
`∀ᵐ t ∂π`, for every representative of the supremum (infimum). -/
theorem solution {S : Type*} [MeasurableSpace S] (π : Measure S) [SigmaFinite π]
    (Ln : ℕ → Set SubProb) (hLn : ∀ n, IsSigmaSublattice (Ln n))
    (Bn : ℕ → Set S) (hBn : ∀ n, MeasurableSet (Bn n)) :
    DedekindSuperCompleteOrd (constrainedFlows π Ln Bn) ∧
    (∀ M : Set (constrainedFlows π Ln Bn), M.Nonempty → BddAbove M → DirectedOn (· ≤ ·) M →
      (∃ b, IsLUB M b) ∧
      ∃ μ : ℕ → constrainedFlows π Ln Bn, (∀ n, μ n ∈ M) ∧ (∀ n, μ n ≤ μ (n + 1)) ∧
        ∀ b, IsLUB M b → ∀ᵐ t ∂π, WeakConv (fun n => (μ n).1.1 t) (b.1.1 t)) ∧
    (∀ M : Set (constrainedFlows π Ln Bn), M.Nonempty → BddBelow M → DirectedOn (· ≥ ·) M →
      (∃ b, IsGLB M b) ∧
      ∃ μ : ℕ → constrainedFlows π Ln Bn, (∀ n, μ n ∈ M) ∧ (∀ n, μ (n + 1) ≤ μ n) ∧
        ∀ b, IsGLB M b → ∀ᵐ t ∂π, WeakConv (fun n => (μ n).1.1 t) (b.1.1 t)) := by
          open Set Filter Topology in
          · have hR : ∀ (μ : Measure ℝ) (s : ℝ), μ (Ioi s) = ⨆ q : {q : ℚ // s < q}, μ (Ioi (q.1 : ℝ)) := by
              intro μ s
              have hU : Ioi s = ⋃ q : {q : ℚ // s < q}, Ioi (q.1 : ℝ) := by
                ext x; simp only [mem_Ioi, mem_iUnion]
                constructor
                · intro h; obtain ⟨q, h1, h2⟩ := exists_rat_btwn h; exact ⟨⟨q, h1⟩, h2⟩
                · rintro ⟨q, hq⟩; exact q.2.trans hq
              rw [hU]
              apply Directed.measure_iUnion
              intro a b
              refine ⟨⟨min a.1 b.1, ?_⟩, ?_, ?_⟩
              · simp only [Rat.cast_min, lt_min_iff]; exact ⟨a.2, b.2⟩
              · intro x hx; simp only [mem_Ioi, Rat.cast_min] at hx ⊢; exact lt_of_le_of_lt (min_le_left _ _) hx
              · intro x hx; simp only [mem_Ioi, Rat.cast_min] at hx ⊢; exact lt_of_le_of_lt (min_le_right _ _) hx
            have hLEQ : ∀ μ ν : SubProb, (∀ q : ℚ, μ.1 (Ioi (q : ℝ)) ≤ ν.1 (Ioi (q : ℝ))) → μ ≤ ν := by
              intro μ ν h s
              show μ.1 (Ioi s) ≤ ν.1 (Ioi s)
              rw [hR μ.1 s, hR ν.1 s]
              exact iSup_mono fun q => h q.1
            have hmk : ∀ (H : ℚ → ENNReal) (ρ : SubProb), Antitone H → (∀ q, H q ≤ ρ.1 (Ioi (q : ℝ))) →
              ∃ ν : SubProb, ∀ s : ℝ, ν.1 (Ioi s) = ⨆ q : {q : ℚ // s < q}, H q.1 := by
              intro H ρ hH hρ
              set h : ℝ → ENNReal := fun s => ⨆ q : {q : ℚ // s < q}, H q.1 with hh
              have hρ1 : ρ.1 univ ≤ 1 := ρ.2
              have hle : ∀ s, h s ≤ ρ.1 (Ioi s) := by
                intro s; apply iSup_le; intro q; exact (hρ q.1).trans (measure_mono (Ioi_subset_Ioi q.2.le))
              have hle1 : ∀ s, h s ≤ 1 := fun s => (hle s).trans ((measure_mono (subset_univ _)).trans hρ1)
              have hfin : ∀ s, h s ≠ ⊤ := fun s => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 s)
              have hanti : Antitone h := by
                intro a b hab; apply iSup_le; intro q
                exact le_iSup (fun q : {q : ℚ // a < q} => H q.1) ⟨q.1, lt_of_le_of_lt hab q.2⟩
              have hrc : ∀ x, Tendsto h (𝓝[>] x) (𝓝 (h x)) := by
                intro x
                have := hanti.tendsto_nhdsGT x
                convert this using 2
                apply le_antisymm
                · apply iSup_le; intro q
                  have hx : x < ((x + q.1) / 2 : ℝ) := by linarith [q.2]
                  refine le_trans ?_ (le_csSup (OrderTop.bddAbove _) ⟨_, hx, rfl⟩)
                  exact le_iSup (fun r : {r : ℚ // ((x + q.1)/2 : ℝ) < r} => H r.1) ⟨q.1, by linarith [q.2]⟩
                · apply csSup_le
                  · exact ⟨h (x+1), x+1, by simp, rfl⟩
                  · rintro _ ⟨y, hy, rfl⟩; exact hanti (le_of_lt hy)
              set f : ℝ → ℝ := fun x => -(h x).toReal with hf
              have fmono : Monotone f := by
                intro a b hab
                simp only [hf, neg_le_neg_iff]
                exact ENNReal.toReal_mono (hfin a) (hanti hab)
              have frc : ∀ x, ContinuousWithinAt f (Ici x) x := by
                intro x
                rw [← continuousWithinAt_Ioi_iff_Ici]
                exact ((ENNReal.tendsto_toReal (hfin x)).comp (hrc x)).neg
              let F : StieltjesFunction ℝ := ⟨f, fmono, frc⟩
              -- limit at top
              have hinf : ⨅ x, h x = 0 := by
                refine le_antisymm ?_ (zero_le : (0:ENNReal) ≤ _)
                have h1 : ⨅ n : ℕ, ρ.1 (Ioi (n : ℝ)) = 0 := by
                  rw [← Directed.measure_iInter]
                  · have : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
                      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
                      obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩
                    rw [this, measure_empty]
                  · intro n; exact measurableSet_Ioi.nullMeasurableSet
                  · intro a b; refine ⟨max a b, ?_, ?_⟩ <;> intro y hy <;> simp only [mem_Ioi, Nat.cast_max] at hy ⊢
                    · exact lt_of_le_of_lt (le_max_left _ _) hy
                    · exact lt_of_le_of_lt (le_max_right _ _) hy
                  · exact ⟨0, ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans hρ1)⟩
                rw [← h1]
                exact le_iInf fun n => (iInf_le _ (n:ℝ)).trans (hle n)
              have htop : Tendsto f atTop (𝓝 0) := by
                have h1 : Tendsto h atTop (𝓝 0) := by rw [← hinf]; exact tendsto_atTop_iInf hanti
                have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).neg
                simpa using this
              have hsup_le : ⨆ x, h x ≤ 1 := iSup_le hle1
              have hbot : Tendsto f atBot (𝓝 (-(⨆ x, h x).toReal)) := by
                have h1 : Tendsto h atBot (𝓝 (⨆ x, h x)) := tendsto_atBot_iSup hanti
                exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hsup_le)).comp h1).neg
              refine ⟨⟨F.measure, ?_⟩, ?_⟩
              · rw [F.measure_univ hbot htop]
                simp only [sub_neg_eq_add, zero_add]
                rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hsup_le)]
                exact hsup_le
              · intro s
                show F.measure (Ioi s) = h s
                rw [F.measure_Ioi htop]
                show ENNReal.ofReal (0 - f s) = h s
                simp only [hf, zero_sub, neg_neg]
                exact ENNReal.ofReal_toReal (hfin s)
            have hmeas : ∀ (H : S → ℚ → ENNReal) (ν : S → SubProb),
              (∀ q, Measurable fun t => H t q) →
              (∀ t s, (ν t).1 (Ioi s) = ⨆ q : {q : ℚ // s < q}, H t q.1) → Measurable ν := by
              intro H ν hH hν
              have hb : ∀ s : ℝ, Measurable fun t => (ν t).1 (Ioi s) := by
                intro s; simp_rw [hν]; exact Measurable.iSup fun q => hH q.1
              have hfin : ∀ t, IsFiniteMeasure (ν t).1 := fun t => ⟨lt_of_le_of_lt (ν t).2 ENNReal.one_lt_top⟩
              apply Measurable.subtype_mk
              refine @Measurable.measure_of_isPiSystem _ _ _ _ (fun t => (ν t).1) hfin _ ?_ isPiSystem_Ioi ?_ ?_
              · exact (borel_eq_generateFrom_Ioi ℝ).symm ▸ (BorelSpace.measurable_eq (α := ℝ))
              · rintro _ ⟨s, rfl⟩; exact hb s
              · have : ∀ t, (ν t).1 univ = ⨆ n : ℕ, (ν t).1 (Ioi (-(n:ℝ))) := by
                  intro t
                  have hU : (univ : Set ℝ) = ⋃ n : ℕ, Ioi (-(n:ℝ)) := by
                    ext x; simp only [mem_univ, mem_iUnion, mem_Ioi, true_iff]
                    obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
                  rw [show (ν t).1 univ = (ν t).1 (⋃ n : ℕ, Ioi (-(n:ℝ))) from congrArg (fun A => (ν t).1 A) hU]
                  apply Monotone.measure_iUnion
                  intro a b hab; apply Ioi_subset_Ioi; simp only [neg_le_neg_iff, Nat.cast_le]; exact hab
                simp_rw [this]; exact Measurable.iSup fun n => hb _
            have hsel :
              ∀ (M0 : Set (constrainedFlows π Ln Bn)) (_ : Nonempty M0) (f : M0 → ℚ → S → ENNReal), (∀ i q, Measurable (f i q)) →
              (∀ i q t, f i q t ≤ 1) → ∃ c : ℕ → M0, ∀ i, ∀ᵐ t ∂π, ∀ q, f i q t ≤ ⨆ n, f (c n) q t := by
              intro M0 hι f hf hf1
              -- one rational at a time
              have one : ∀ q : ℚ, ∃ c : ℕ → M0, ∀ i, ∀ᵐ t ∂π, f i q t ≤ ⨆ n, f (c n) q t := by
                intro q
                set π' := π.toFinite
                let φ : (ℕ → M0) → ENNReal := fun c => ∫⁻ t, ⨆ n, f (c n) q t ∂π'
                set s := ⨆ c, φ c with hs
                have hφ : ∀ c, φ c ≤ π' univ := by
                  intro c
                  calc φ c ≤ ∫⁻ _t, 1 ∂π' := lintegral_mono fun t => iSup_le fun n => hf1 _ _ _
                    _ = π' univ := by simp
                have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top π' univ) (iSup_le hφ)
                have happ : ∀ k : ℕ, ∃ c, s < φ c + (k : ENNReal)⁻¹ := by
                  intro k
                  have hk : (k : ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k)
                  have : s < ⨆ c, (φ c + (k : ENNReal)⁻¹) := by
                    rw [← ENNReal.iSup_add]; exact ENNReal.lt_add_right hsfin hk
                  exact lt_iSup_iff.1 this
                choose cs hcs using happ
                let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
                let c : ℕ → M0 := fun m => cs (e m).1 (e m).2
                have hcsup : ∀ k t, ⨆ n, f (cs k n) q t ≤ ⨆ n, f (c n) q t := by
                  intro k t
                  exact iSup_le fun n => le_iSup_of_le (e.symm (k, n)) (by simp [c])
                have hsc : s ≤ φ c := by
                  apply ENNReal.le_of_forall_pos_le_add
                  intro ε hε _
                  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ENNReal)) (by simpa using hε.ne')
                  calc s ≤ φ (cs k) + (k : ENNReal)⁻¹ := (hcs k).le
                    _ ≤ φ c + ε := add_le_add (lintegral_mono fun t => hcsup k t) hk.le
                have hmeasg : ∀ d : ℕ → M0, Measurable fun t => ⨆ n, f (d n) q t :=
                  fun d => Measurable.iSup fun n => hf _ _
                refine ⟨c, fun i => ?_⟩
                let d : ℕ → M0 := fun n => Nat.casesOn n i c
                have hgd : ∀ t, (⨆ n, f (c n) q t) ≤ ⨆ n, f (d n) q t :=
                  fun t => iSup_le fun n => le_iSup_of_le (n+1) le_rfl
                have hfin : φ c ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top π' univ) (hφ c)
                have hae := ae_eq_of_ae_le_of_lintegral_le (μ := π') (Filter.Eventually.of_forall hgd) hfin
                  (hmeasg d).aemeasurable ((le_iSup φ d).trans hsc)
                have hae2 : ∀ᵐ t ∂π', f i q t ≤ ⨆ n, f (c n) q t := by
                  filter_upwards [hae] with t ht
                  rw [ht]; exact le_iSup_of_le 0 le_rfl
                exact (absolutelyContinuous_toFinite π).ae_le hae2
              choose cq hcq using one
              let e2 : ℕ ≃ ℚ × ℕ := (Denumerable.eqv (ℚ × ℕ)).symm
              refine ⟨fun m => cq (e2 m).1 (e2 m).2, fun i => ?_⟩
              rw [ae_all_iff]
              intro q
              filter_upwards [hcq q i] with t ht
              refine ht.trans (iSup_le fun n => le_iSup_of_le (e2.symm (q, n)) (by simp))
            have hFm : ∀ (x : L0st π) (s : ℝ), Measurable fun t => (x.1 t).1 (Ioi s) := fun x s =>
              (Measure.measurable_coe measurableSet_Ioi).comp (measurable_subtype_coe.comp x.2)
            have hF1 : ∀ (ν : SubProb) (A : Set ℝ), ν.1 A ≤ 1 := fun ν A => (measure_mono (subset_univ A)).trans ν.2
            have hle : ∀ a b : SubProb, a ≤ b ↔ ∀ s, a.1 (Ioi s) ≤ b.1 (Ioi s) := fun a b => Iff.rfl
            have hleL : ∀ x y : constrainedFlows π Ln Bn, x ≤ y ↔ ∀ᵐ t ∂π, x.1.1 t ≤ y.1.1 t :=
              fun x y => Iff.rfl
            have SUP : ∀ M : Set (constrainedFlows π Ln Bn), M.Nonempty → BddAbove M →
                ∃ c : ℕ → constrainedFlows π Ln Bn, (∀ n, c n ∈ M) ∧ ∃ b, IsLUB M b ∧ IsLUB (range c) b ∧
                  ∀ᵐ t ∂π, ∀ s : ℝ, (b.1.1 t).1 (Ioi s) = ⨆ n, ((c n).1.1 t).1 (Ioi s) := by
              rintro M ⟨x0, hx0⟩ ⟨u, hu⟩
              obtain ⟨c', hc'⟩ := hsel M ⟨⟨x0, hx0⟩⟩ (fun x q t => (x.1.1.1 t).1 (Ioi (q:ℝ)))
                (fun x q => hFm _ _) (fun x q t => hF1 _ _)
              let c : ℕ → constrainedFlows π Ln Bn := fun n => (c' n).1
              have hcM : ∀ n, c n ∈ M := fun n => (c' n).2
              let H : S → ℚ → ENNReal := fun t q =>
                ⨆ n, ((c n).1.1 t).1 (Ioi (q:ℝ)) ⊓ (u.1.1 t).1 (Ioi (q:ℝ))
              have hex : ∀ t, ∃ ν : SubProb, ∀ s : ℝ, ν.1 (Ioi s) = ⨆ q : {q : ℚ // s < q}, H t q.1 := by
                intro t
                apply hmk (H t) (u.1.1 t)
                · intro a b hab; apply iSup_mono; intro n
                  have : Ioi (b:ℝ) ⊆ Ioi (a:ℝ) := Ioi_subset_Ioi (by exact_mod_cast hab)
                  exact inf_le_inf (measure_mono this) (measure_mono this)
                · intro q; exact iSup_le fun n => inf_le_right
              choose ν hν using hex
              have hνm : Measurable ν :=
                hmeas H ν (fun q => Measurable.iSup fun n => (hFm _ _).inf (hFm _ _)) hν
              let b0 : L0st π := ⟨ν, hνm⟩
              have hgood : ∀ᵐ t ∂π, ∀ n, (c n).1.1 t ≤ u.1.1 t := ae_all_iff.2 fun n => hu (hcM n)
              have hform : ∀ t, (∀ n, (c n).1.1 t ≤ u.1.1 t) →
                  ∀ s : ℝ, (ν t).1 (Ioi s) = ⨆ n, ((c n).1.1 t).1 (Ioi s) := by
                intro t ht s
                rw [hν t s]
                have : ∀ q : ℚ, H t q = ⨆ n, ((c n).1.1 t).1 (Ioi (q:ℝ)) :=
                  fun q => iSup_congr fun n => inf_eq_left.2 (ht n q)
                simp_rw [this]
                rw [iSup_comm]
                exact iSup_congr fun n => (hR _ s).symm
              have hb0 : b0 ∈ constrainedFlows π Ln Bn := by
                intro k
                have h1 : π {t | ¬ ∀ n, (c n).1.1 t ≤ u.1.1 t} = 0 := ae_iff.1 hgood
                have h2 : ∀ n, π ({t | (c n).1.1 t ∉ Ln k} ∩ Bn k) = 0 := fun n => (c n).2 k
                have h3 : π ({t | u.1.1 t ∉ Ln k} ∩ Bn k) = 0 := u.2 k
                refine measure_mono_null ?_
                  (measure_union_null (measure_union_null h1 (measure_iUnion_null h2)) h3)
                rintro t ⟨ht, htB⟩
                by_contra hcon
                simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff, not_or, not_exists,
                  not_and, not_not] at hcon
                obtain ⟨⟨hg, hcn⟩, hut⟩ := hcon
                apply ht
                refine (hLn k).2.2.1 (range fun n => (c n).1.1 t) ?_ (countable_range _) (range_nonempty _)
                  ⟨u.1.1 t, by by_contra h; exact hut h htB, ?_⟩ (ν t) ⟨?_, ?_⟩
                · rintro _ ⟨n, rfl⟩; by_contra h; exact hcn n h htB
                · rintro _ ⟨n, rfl⟩; exact hg n
                · rintro _ ⟨n, rfl⟩; rw [hle]; intro s; rw [hform t hg s]
                  exact le_iSup (fun n => ((c n).1.1 t).1 (Ioi s)) n
                · intro w hw; rw [hle]; intro s; rw [hform t hg s]
                  exact iSup_le fun n => (hle _ _).1 (hw ⟨n, rfl⟩) s
              let b : constrainedFlows π Ln Bn := ⟨b0, hb0⟩
              have hleast : ∀ y, y ∈ upperBounds (range c) → b ≤ y := by
                intro y hy
                have : ∀ᵐ t ∂π, ∀ n, (c n).1.1 t ≤ y.1.1 t := ae_all_iff.2 fun n => hy ⟨n, rfl⟩
                rw [hleL]
                filter_upwards [hgood, this] with t ht hty
                rw [hle]; intro s
                show (ν t).1 (Ioi s) ≤ _
                rw [hform t ht s]
                exact iSup_le fun n => (hle _ _).1 (hty n) s
              refine ⟨c, hcM, b, ⟨?_, ?_⟩, ⟨?_, hleast⟩, ?_⟩
              · intro x hx
                rw [hleL]
                filter_upwards [hc' ⟨x, hx⟩, hgood] with t ht hg
                apply hLEQ
                intro q
                show _ ≤ (ν t).1 (Ioi (q:ℝ))
                rw [hform t hg]
                exact ht q
              · intro y hy
                exact hleast y (by rintro _ ⟨n, rfl⟩; exact hy (hcM n))
              · rintro _ ⟨n, rfl⟩
                rw [hleL]
                filter_upwards [hgood] with t ht
                rw [hle]; intro s
                show _ ≤ (ν t).1 (Ioi s)
                rw [hform t ht s]
                exact le_iSup (fun n => ((c n).1.1 t).1 (Ioi s)) n
              · filter_upwards [hgood] with t ht using hform t ht
            have INF : ∀ M : Set (constrainedFlows π Ln Bn), M.Nonempty → BddBelow M →
                ∃ c : ℕ → constrainedFlows π Ln Bn, (∀ n, c n ∈ M) ∧ ∃ b, IsGLB M b ∧ IsGLB (range c) b ∧
                  ∀ t, ∀ s : ℝ, (b.1.1 t).1 (Ioi s) =
                    ⨆ q : {q : ℚ // s < q}, ⨅ n, ((c n).1.1 t).1 (Ioi (q.1:ℝ)) := by
              rintro M ⟨x0, hx0⟩ ⟨l, hl⟩
              obtain ⟨c', hc'⟩ := hsel M ⟨⟨x0, hx0⟩⟩ (fun x q t => 1 - (x.1.1.1 t).1 (Ioi (q:ℝ)))
                (fun x q => measurable_const.sub (hFm _ _)) (fun x q t => tsub_le_self)
              let c : ℕ → constrainedFlows π Ln Bn := fun n => (c' n).1
              have hcM : ∀ n, c n ∈ M := fun n => (c' n).2
              have hc'' : ∀ x ∈ M, ∀ᵐ t ∂π, ∀ q : ℚ,
                  ⨅ n, ((c n).1.1 t).1 (Ioi (q:ℝ)) ≤ (x.1.1 t).1 (Ioi (q:ℝ)) := by
                intro x hx
                filter_upwards [hc' ⟨x, hx⟩] with t ht q
                have h1 := ht q
                rw [← ENNReal.sub_iInf] at h1
                exact (ENNReal.sub_le_sub_iff_left ((iInf_le (fun i => (((c' i).1.1.1 t).1 (Ioi (q:ℝ)))) 0).trans (hF1 _ _)) ENNReal.one_ne_top).1 h1
              let H : S → ℚ → ENNReal := fun t q => ⨅ n, ((c n).1.1 t).1 (Ioi (q:ℝ))
              have hex : ∀ t, ∃ ν : SubProb, ∀ s : ℝ, ν.1 (Ioi s) = ⨆ q : {q : ℚ // s < q}, H t q.1 := by
                intro t
                apply hmk (H t) ((c 0).1.1 t)
                · intro a b hab; apply iInf_mono; intro n
                  exact measure_mono (Ioi_subset_Ioi (by exact_mod_cast hab))
                · intro q; exact iInf_le _ 0
              choose ν hν using hex
              have hνm : Measurable ν := hmeas H ν (fun q => Measurable.iInf fun n => hFm _ _) hν
              let b0 : L0st π := ⟨ν, hνm⟩
              have hlow : ∀ t n, ν t ≤ (c n).1.1 t := by
                intro t n; rw [hle]; intro s
                rw [hν t s, hR _ s]
                exact iSup_mono fun q => iInf_le _ n
              have hgreat : ∀ t (w : SubProb), (∀ n, w ≤ (c n).1.1 t) → w ≤ ν t := by
                intro t w hw; rw [hle]; intro s
                rw [hν t s, hR w.1 s]
                exact iSup_mono fun q => le_iInf fun n => (hle _ _).1 (hw n) q.1
              have hgood : ∀ᵐ t ∂π, ∀ n, l.1.1 t ≤ (c n).1.1 t := ae_all_iff.2 fun n => hl (hcM n)
              have hb0 : b0 ∈ constrainedFlows π Ln Bn := by
                intro k
                have h1 : π {t | ¬ ∀ n, l.1.1 t ≤ (c n).1.1 t} = 0 := ae_iff.1 hgood
                have h2 : ∀ n, π ({t | (c n).1.1 t ∉ Ln k} ∩ Bn k) = 0 := fun n => (c n).2 k
                have h3 : π ({t | l.1.1 t ∉ Ln k} ∩ Bn k) = 0 := l.2 k
                refine measure_mono_null ?_
                  (measure_union_null (measure_union_null h1 (measure_iUnion_null h2)) h3)
                rintro t ⟨ht, htB⟩
                by_contra hcon
                simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff, not_or, not_exists,
                  not_and, not_not] at hcon
                obtain ⟨⟨hg, hcn⟩, hlt⟩ := hcon
                apply ht
                refine (hLn k).2.2.2 (range fun n => (c n).1.1 t) ?_ (countable_range _) (range_nonempty _)
                  ⟨l.1.1 t, by by_contra h; exact hlt h htB, ?_⟩ (ν t) ⟨?_, ?_⟩
                · rintro _ ⟨n, rfl⟩; by_contra h; exact hcn n h htB
                · rintro _ ⟨n, rfl⟩; exact hg n
                · rintro _ ⟨n, rfl⟩; exact hlow t n
                · intro w hw; exact hgreat t w fun n => hw ⟨n, rfl⟩
              let b : constrainedFlows π Ln Bn := ⟨b0, hb0⟩
              have hgr : ∀ y, y ∈ lowerBounds (range c) → y ≤ b := by
                intro y hy
                have : ∀ᵐ t ∂π, ∀ n, y.1.1 t ≤ (c n).1.1 t := ae_all_iff.2 fun n => hy ⟨n, rfl⟩
                rw [hleL]
                filter_upwards [this] with t hty
                exact hgreat t _ hty
              refine ⟨c, hcM, b, ⟨?_, ?_⟩, ⟨?_, hgr⟩, hν⟩
              · intro x hx
                rw [hleL]
                filter_upwards [hc'' x hx] with t ht
                show ν t ≤ _
                rw [hle]; intro s
                rw [hν t s, hR _ s]
                exact iSup_mono fun q => ht q.1
              · intro y hy
                exact hgr y (by rintro _ ⟨n, rfl⟩; exact hy (hcM n))
              · rintro _ ⟨n, rfl⟩
                rw [hleL]
                exact Filter.Eventually.of_forall fun t => hlow t n
            refine ⟨⟨fun M hne hbdd => ?_, fun M hne hbdd => ?_⟩, fun M hne hbdd hdir => ?_,
              fun M hne hbdd hdir => ?_⟩
            · obtain ⟨c, hcM, b, h1, h2, -⟩ := SUP M hne hbdd
              exact ⟨b, h1, range c, range_subset_iff.2 hcM, countable_range c, h2⟩
            · obtain ⟨c, hcM, b, h1, h2, -⟩ := INF M hne hbdd
              exact ⟨b, h1, range c, range_subset_iff.2 hcM, countable_range c, h2⟩
            · obtain ⟨c, hcM, b, h1, h2, h3⟩ := SUP M hne hbdd
              refine ⟨⟨b, h1⟩, ?_⟩
              have hd : ∀ x : M, ∀ y : M, ∃ z : M, x.1 ≤ z.1 ∧ y.1 ≤ z.1 := fun x y => by
                obtain ⟨z, hz, h1, h2⟩ := hdir x.1 x.2 y.1 y.2; exact ⟨⟨z, hz⟩, h1, h2⟩
              choose g hg1 hg2 using hd
              let m : ℕ → M := fun n => Nat.rec ⟨c 0, hcM 0⟩ (fun k z => g z ⟨c (k+1), hcM (k+1)⟩) n
              have hcm : ∀ n, c n ≤ (m n).1 := by
                intro n; cases n with
                | zero => exact le_rfl
                | succ k => exact hg2 (m k) ⟨c (k+1), hcM (k+1)⟩
              have hmono : ∀ n, (m n).1 ≤ (m (n+1)).1 := fun n => hg1 (m n) ⟨c (n+1), hcM (n+1)⟩
              refine ⟨fun n => (m n).1, fun n => (m n).2, hmono, ?_⟩
              intro b' hb'
              have hb'b : b' ≤ b := hb'.2 h1.1
              filter_upwards [ae_all_iff.2 (fun n => hb'.1 (m n).2), ae_all_iff.2 hcm,
                ae_all_iff.2 hmono, (hleL _ _).1 hb'b, h3] with t hmb hcm' hmono' hb'bt h3t
              intro s _
              have key : ⨆ n, (((m n).1).1.1 t).1 (Ioi s) = (b'.1.1 t).1 (Ioi s) :=
                le_antisymm (iSup_le fun n => (hle _ _).1 (hmb n) s)
                  (((hle _ _).1 hb'bt s).trans (by rw [h3t s]; exact iSup_mono fun n => (hle _ _).1 (hcm' n) s))
              have tend : Tendsto (fun n => (((m n).1).1.1 t).1 (Ioi s)) atTop (𝓝 ((b'.1.1 t).1 (Ioi s))) := by
                rw [← key]
                exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => (hle _ _).1 (hmono' n) s)
              exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF1 _ _))).comp tend
            · obtain ⟨c, hcM, b, h1, h2, h3⟩ := INF M hne hbdd
              refine ⟨⟨b, h1⟩, ?_⟩
              have hd : ∀ x : M, ∀ y : M, ∃ z : M, z.1 ≤ x.1 ∧ z.1 ≤ y.1 := fun x y => by
                obtain ⟨z, hz, h1, h2⟩ := hdir x.1 x.2 y.1 y.2; exact ⟨⟨z, hz⟩, h1, h2⟩
              choose g hg1 hg2 using hd
              let m : ℕ → M := fun n => Nat.rec ⟨c 0, hcM 0⟩ (fun k z => g z ⟨c (k+1), hcM (k+1)⟩) n
              have hcm : ∀ n, (m n).1 ≤ c n := by
                intro n; cases n with
                | zero => exact le_rfl
                | succ k => exact hg2 (m k) ⟨c (k+1), hcM (k+1)⟩
              have hmono : ∀ n, (m (n+1)).1 ≤ (m n).1 := fun n => hg1 (m n) ⟨c (n+1), hcM (n+1)⟩
              refine ⟨fun n => (m n).1, fun n => (m n).2, hmono, ?_⟩
              intro b' hb'
              have hbb' : b ≤ b' := hb'.2 h1.1
              filter_upwards [ae_all_iff.2 (fun n => hb'.1 (m n).2), ae_all_iff.2 hcm,
                ae_all_iff.2 hmono, (hleL _ _).1 hbb'] with t hmb hcm' hmono' hbb't
              intro s hcont
              set ℓ := ⨅ n, (((m n).1).1.1 t).1 (Ioi s) with hℓ
              have hℓfin : ℓ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ 0).trans (hF1 _ _))
              have tend : Tendsto (fun n => (((m n).1).1.1 t).1 (Ioi s)) atTop (𝓝 ℓ) :=
                tendsto_atTop_iInf (antitone_nat_of_succ_le fun n => (hle _ _).1 (hmono' n) s)
              have hlow : (b'.1.1 t).1 (Ioi s) ≤ ℓ := le_iInf fun n => (hle _ _).1 (hmb n) s
              have hup : ∀ q : ℝ, q < s → ℓ.toReal ≤ survival (b'.1.1 t) q := by
                intro q hq
                obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq
                unfold survival
                apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hF1 _ _))
                refine le_trans ?_ ((hle _ _).1 hbb't q)
                rw [h3 t q]
                refine le_trans ?_ (le_iSup _ ⟨r, hr1⟩)
                exact le_iInf fun n => (iInf_le _ n).trans (((hle _ _).1 (hcm' n) s).trans
                  (measure_mono (Ioi_subset_Ioi hr2.le)))
              have heq : ℓ.toReal = survival (b'.1.1 t) s := by
                apply le_antisymm
                · have ht2 : Tendsto (survival (b'.1.1 t)) (𝓝[<] s) (𝓝 (survival (b'.1.1 t) s)) :=
                    hcont.tendsto.mono_left nhdsWithin_le_nhds
                  exact ge_of_tendsto ht2 (eventually_nhdsWithin_of_forall fun q hq => hup q hq)
                · exact ENNReal.toReal_mono hℓfin hlow
              show Tendsto (fun n => survival ((m n).1.1.1 t) s) atTop (𝓝 (survival (b'.1.1 t) s))
              rw [← heq]
              exact (ENNReal.tendsto_toReal hℓfin).comp tend
