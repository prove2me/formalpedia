-- Prove2me | solution 1 for ObjectCentric.compositional_contrast_identifiable
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:03:57.86079+00:00
-- url     : https://prove2.me/submissions/99eb6c93-bb78-4a0c-a68f-2cc34d507158

import Mathlib
import Definitions.hex_54.hex_fa.Def_ObjectCentric_Basic

open MeasureTheory

namespace ObjectCentric

theorem _root_.solution {K M N : ℕ} (hM : 0 < M) (X : Set (Obs N))
    (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
    (hfc : IsCompositional f) (hfi : IsIrreducible f)
    (pz : Measure (Lat K M)) [IsProbabilityMeasure pz] [pz.IsOpenPosMeasure]
    (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N)
    (hghat : ContDiffOn ℝ 1 ghat X) (hfhat : ContDiff ℝ 1 fhat) (hfhatX : Set.range fhat ⊆ X)
    (lam : ℝ) (hlam : 0 < lam) (hobj : aeObjective f pz ghat fhat lam = 0) :
    SlotIdentifies f ghat := by
  classical
  let H := ghat ∘ f
  let G := g ∘ fhat
  have hcH : ContDiff ℝ 1 H := hghat.comp_contDiff hf.1 fun z => hf.2.2.1 ▸ ⟨z,rfl⟩
  have hcG : ContDiff ℝ 1 G := hf.2.1.comp_contDiff hfhat fun z => hfhatX ⟨z,rfl⟩
  have hentry (n : Fin N) (k : Fin K) (m : Fin M) :
      Continuous fun z => slotGrad fhat z n k m :=
    (continuous_apply n).comp ((hfhat.continuous_fderiv_apply (by decide)).comp
      (Continuous.prodMk continuous_id continuous_const))
  have hcC : Continuous (compContrast fhat) := by
    unfold compContrast l2norm
    fun_prop (disch := assumption)
  let L := fun z => sqDist (fhat (H z)) (f z) + lam * compContrast fhat (H z)
  have hcL : Continuous L := by
    dsimp only [L, sqDist]
    have := hcH.continuous
    have := hfhat.continuous
    have := hf.1.continuous
    fun_prop
  have hzero : (fun z => ENNReal.ofReal (L z)) = fun _ => 0 :=
    Measure.eq_of_ae_eq ((lintegral_eq_zero_iff ((ENNReal.continuous_ofReal.comp hcL).measurable)).mp hobj)
      (ENNReal.continuous_ofReal.comp hcL) continuous_const
  have hnC (w : Lat K M) : 0 ≤ compContrast fhat w := by
    unfold compContrast l2norm
    positivity
  have hpoint (z : Lat K M) : fhat (H z) = f z ∧ compContrast fhat (H z) = 0 := by
    have hle := ENNReal.ofReal_eq_zero.mp (congrFun hzero z)
    change sqDist (fhat (H z)) (f z) + lam * compContrast fhat (H z) ≤ 0 at hle
    have hd : 0 ≤ sqDist (fhat (H z)) (f z) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hdz : sqDist (fhat (H z)) (f z) = 0 := by linarith [mul_nonneg hlam.le (hnC (H z))]
    refine ⟨?_, by nlinarith [hnC (H z)]⟩
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (fhat (H z) j - f z j))).mp hdz i (Finset.mem_univ i)
    nlinarith
  have hleft : Function.LeftInverse G H := fun z => by
    change g (fhat (H z)) = z
    rw [(hpoint z).1, hf.2.2.2]
  have hopen : IsOpenMap H := by
    apply isOpenMap_iff_nhds_le.mpr
    intro z
    apply Eq.ge
    apply HasStrictFDerivAt.map_nhds_eq_of_surj (hcH.contDiffAt.hasStrictFDerivAt (by decide))
    apply LinearMap.range_eq_top.mpr
    apply LinearMap.surjective_of_injective
    have hc := ((hcG.differentiable one_ne_zero (H z)).hasFDerivAt.comp z
      (hcH.differentiable one_ne_zero z).hasFDerivAt)
    rw [show G ∘ H = id from funext hleft] at hc
    have he := hc.unique (hasFDerivAt_id z)
    intro u v huv
    exact (show Function.LeftInverse (fderiv ℝ G (H z)) (fderiv ℝ H z) from
      fun w => DFunLike.congr_fun he w).injective huv
  have hclosed : IsClosed (Set.range H) := by
    have he : Set.range H = {w | H (G w) = w} := by
      ext w
      constructor
      · rintro ⟨z,rfl⟩
        exact congrArg H (hleft z)
      · exact fun hw => ⟨G w, hw⟩
    rw [he]
    exact isClosed_eq (hcH.continuous.comp hcG.continuous) continuous_id
  have hsur : Function.Surjective H := Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (Set.range_nonempty H))
  have hhat : IsDiffeoWithInv fhat ghat X := by
    refine ⟨hfhat, hghat, Set.Subset.antisymm hfhatX ?_, ?_⟩
    · rw [← hf.2.2.1]
      rintro _ ⟨z,rfl⟩
      exact ⟨H z,(hpoint z).1⟩
    · intro w
      obtain ⟨z,rfl⟩ := hsur w
      rw [(hpoint z).1]
      rfl
  have hcontrast (w : Lat K M) : compContrast fhat w = 0 := by
    obtain ⟨z,rfl⟩ := hsur w
    exact (hpoint z).2
  have hciff : IsCompositional fhat ↔ ∀ w, compContrast fhat w = 0 := by
    have hl0 : ∀ v : Fin M → ℝ, 0 ≤ l2norm v := fun v => Real.sqrt_nonneg _
    have hlz : ∀ v : Fin M → ℝ, l2norm v = 0 ↔ v = 0 := by
      intro v
      constructor
      · intro h
        rw [l2norm, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _),
          Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h
        funext i
        exact (pow_eq_zero_iff two_ne_zero).mp (h i (Finset.mem_univ _))
      · intro h; simp [l2norm, h]
    unfold IsCompositional compContrast
    constructor
    · intro h z
      apply Finset.sum_eq_zero; intro n _
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro j hj
      have hkj : k ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      by_cases hk : slotGrad fhat z n k = 0
      · rw [hk, (hlz 0).mpr rfl, zero_mul]
      · have hn : n ∉ indexSet fhat z j := fun hn => Set.disjoint_left.mp (h z k j hkj) hk hn
        have hj0 : slotGrad fhat z n j = 0 := by simpa [indexSet] using hn
        rw [hj0, (hlz 0).mpr rfl, mul_zero]
    · intro h z k j hkj
      rw [Set.disjoint_left]
      intro n hk hj
      have key : ∀ a b : Fin K, a < b → slotGrad fhat z n a ≠ 0 → slotGrad fhat z n b ≠ 0 → False := by
        intro a b hab ha hb
        have hpos : 0 < l2norm (slotGrad fhat z n a) * l2norm (slotGrad fhat z n b) :=
          mul_pos (lt_of_le_of_ne (hl0 _) (fun e => ha ((hlz _).mp e.symm)))
            (lt_of_le_of_ne (hl0 _) (fun e => hb ((hlz _).mp e.symm)))
        have hle : l2norm (slotGrad fhat z n a) * l2norm (slotGrad fhat z n b) ≤
            ∑ n, ∑ k, ∑ j ∈ Finset.Ioi k, l2norm (slotGrad fhat z n k) * l2norm (slotGrad fhat z n j) :=
          calc _ ≤ ∑ j ∈ Finset.Ioi a, l2norm (slotGrad fhat z n a) * l2norm (slotGrad fhat z n j) :=
                Finset.single_le_sum (f := fun j => l2norm (slotGrad fhat z n a) * l2norm (slotGrad fhat z n j))
                  (fun j _ => mul_nonneg (hl0 _) (hl0 _)) (Finset.mem_Ioi.mpr hab)
            _ ≤ ∑ k, ∑ j ∈ Finset.Ioi k, l2norm (slotGrad fhat z n k) * l2norm (slotGrad fhat z n j) :=
                Finset.single_le_sum (f := fun k => ∑ j ∈ Finset.Ioi k, l2norm (slotGrad fhat z n k) * l2norm (slotGrad fhat z n j))
                  (fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hl0 _) (hl0 _)) (Finset.mem_univ a)
            _ ≤ _ :=
                Finset.single_le_sum (f := fun n => ∑ k, ∑ j ∈ Finset.Ioi k, l2norm (slotGrad fhat z n k) * l2norm (slotGrad fhat z n j))
                  (fun n _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hl0 _) (hl0 _)) (Finset.mem_univ n)
        linarith [h z]
      rcases lt_or_gt_of_ne hkj with hl | hl
      · exact key k j hl hk hj
      · exact key j k hl hj hk
  
  have hhatc := hciff.mpr hcontrast
  exact open scoped Topology Matrix in open Matrix Filter in by
    have submechanisms_distinct_mechanisms_independent {K M N : ℕ} (hM : 0 < M)
        (X : Set (Obs N)) (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (S₁ S₂ : Set (Fin N)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
        ∀ (z : Lat K M) (k : Fin K), S₁ ⊆ indexSet f z k → S₂ ∩ indexSet f z k = ∅ →
          SubmechIndependent f z S₁ S₂ := by
      classical
      intro z k hS1 hkS2
  
      let A := jac f z
  
      have zero_outside_k_of_S1 :
          ∀ ⦃n⦄, n ∈ S₁ → ∀ ⦃j : Fin K⦄, j ≠ k → slotGrad f z n j = 0 := by
        intro n hn j hne
    
        have hd : Disjoint (indexSet f z k) (indexSet f z j) := hfc z k j hne.symm
        have hIn : n ∈ indexSet f z k := hS1 hn
    
        have : n ∉ indexSet f z j := by
          intro hmem
          have : n ∈ (indexSet f z k ∩ indexSet f z j) := ⟨hIn, hmem⟩
      
          simpa [Set.disjoint_left, Set.mem_inter_iff] using hd.le_bot this
    
        by_contra hne0
        exact this (by simpa [indexSet] using hne0)
      have zero_k_of_S2 :
          ∀ ⦃n⦄, n ∈ S₂ → slotGrad f z n k = 0 := by
        intro n hn
    
        by_contra hne
        have hmem : n ∈ S₂ ∩ indexSet f z k := ⟨hn, by simpa [indexSet] using hne⟩
        have : n ∈ (∅ : Set (Fin N)) := by simpa [hkS2] using hmem
        simpa using this
  
  
      let A1 : Matrix S₁ (Fin K × Fin M) ℝ := A.submatrix (Subtype.val) id
      let A2 : Matrix S₂ (Fin K × Fin M) ℝ := A.submatrix (Subtype.val) id
      set SU : Set (Fin N) := S₁ ∪ S₂
      let AU : Matrix SU (Fin K × Fin M) ℝ := A.submatrix (Subtype.val) id
  
      let S : Submodule ℝ (Fin K × Fin M → ℝ) := Submodule.span ℝ (Set.range A1.row)
      let T : Submodule ℝ (Fin K × Fin M → ℝ) := Submodule.span ℝ (Set.range A2.row)
      let U : Submodule ℝ (Fin K × Fin M → ℝ) := Submodule.span ℝ (Set.range AU.row)
  
      have A1_zero_off_k :
          ∀ r : S₁, ∀ (j : Fin K) (m : Fin M), j ≠ k → A1 r (j, m) = 0 := by
        intro r j m hne
        simpa [A1, slotGrad, A] using congrArg (fun v => v m) (zero_outside_k_of_S1 r.property hne)
      have A2_zero_on_k :
          ∀ r : S₂, ∀ m : Fin M, A2 r (k, m) = 0 := by
        intro r m
        simpa [A2, slotGrad, A] using congrArg (fun v => v m) (zero_k_of_S2 r.property)
  
      let Wk : Submodule ℝ (Fin K × Fin M → ℝ) :=
        { carrier := {v | ∀ {j : Fin K} {m : Fin M}, j ≠ k → v (j, m) = 0}
        , zero_mem' := by intro j m _; rfl
        , add_mem' := by intro u v hu hv j m hj; simpa [hu hj, hv hj]
        , smul_mem' := by intro a v hv j m hj; simpa [Pi.smul_apply, hv hj] }
      let Wne : Submodule ℝ (Fin K × Fin M → ℝ) :=
        { carrier := {v | ∀ m : Fin M, v (k, m) = 0}
        , zero_mem' := by intro _; rfl
        , add_mem' := by intro u v hu hv m; simpa [hu m, hv m]
        , smul_mem' := by intro a v hv m; simpa [Pi.smul_apply, hv m] }
  
      have Wk_inf_Wne_le : Wk ⊓ Wne ≤ ⊥ := by
        intro v hv
        have h1 : ∀ m, v (k, m) = 0 := hv.2
        have h2 : ∀ {j} {m}, j ≠ k → v (j, m) = 0 := hv.1
        have : v = 0 := by
          funext c
          rcases c with ⟨j, m⟩
          by_cases hj : j = k
          · subst hj; simpa using h1 m
          · simpa [hj] using h2 hj
    
        simpa [Submodule.mem_bot, this]
  
      have row_A1_le_Wk : S ≤ Wk := by
        refine Submodule.span_le.mpr ?_
        intro v hv; rcases hv with ⟨r, rfl⟩
        intro j m hj; simpa [Matrix.row] using A1_zero_off_k r j m hj
      have row_A2_le_Wne : T ≤ Wne := by
        refine Submodule.span_le.mpr ?_
        intro v hv; rcases hv with ⟨r, rfl⟩
        intro m; simpa [Matrix.row] using A2_zero_on_k r m
  
      have row_inf_bot : S ⊓ T = ⊥ := by
        apply le_antisymm
        · intro v hv
          have : v ∈ Wk ⊓ Wne := ⟨row_A1_le_Wk hv.1, row_A2_le_Wne hv.2⟩
          exact Wk_inf_Wne_le this
        · exact bot_le
  
  
      have incl1 : S ≤ U := by
        refine Submodule.span_le.mpr ?_
        intro v hv; rcases hv with ⟨r, rfl⟩
    
        have hrow :
            Matrix.row AU ⟨(r : Fin N), by
              have : (r : Fin N) ∈ SU := by
                change (r : Fin N) ∈ S₁ ∪ S₂
                exact Or.inl r.property
              simpa [SU] using this⟩
            = Matrix.row A1 r := by
      
          rfl
        exact hrow ▸
          Submodule.subset_span ⟨⟨(r : Fin N), by
            have : (r : Fin N) ∈ SU := by
              change (r : Fin N) ∈ S₁ ∪ S₂
              exact Or.inl r.property
            simpa [SU] using this⟩, rfl⟩
      have incl2 : T ≤ U := by
        refine Submodule.span_le.mpr ?_
        intro v hv; rcases hv with ⟨r, rfl⟩
        have hrow :
            Matrix.row AU ⟨(r : Fin N), by
              have : (r : Fin N) ∈ SU := by
                change (r : Fin N) ∈ S₁ ∪ S₂
                exact Or.inr r.property
              simpa [SU] using this⟩
            = Matrix.row A2 r := by
          rfl
        exact hrow ▸
          Submodule.subset_span ⟨⟨(r : Fin N), by
            have : (r : Fin N) ∈ SU := by
              change (r : Fin N) ∈ S₁ ∪ S₂
              exact Or.inr r.property
            simpa [SU] using this⟩, rfl⟩
      have AU_row_eq_sup : U = S ⊔ T := by
        apply le_antisymm
        · 
          refine Submodule.span_le.mpr ?_
          intro v hv; rcases hv with ⟨r, rfl⟩
          rcases r with ⟨n, hn⟩
          have hn' : n ∈ S₁ ∪ S₂ := by simpa [SU] using hn
          cases hn' with
          | inl h1 =>
          
              have hrow :
                  Matrix.row AU ⟨n, hn⟩ = Matrix.row A1 ⟨n, h1⟩ := by
            
                have : AU ⟨n, hn⟩ = A1 ⟨n, h1⟩ := by
                  funext c; rfl
                simpa [Matrix.row_def] using this
              have hm : Matrix.row A1 ⟨n, h1⟩ ∈ S :=
                Submodule.subset_span ⟨⟨n, h1⟩, rfl⟩
          
              have hmSup :
                  Matrix.row A1 ⟨n, h1⟩ ∈ S ⊔ T :=
                (show S ≤ S ⊔ T from le_sup_left) hm
          
              simpa [hrow]
                using hmSup
          | inr h2 =>
              have hrow :
                  Matrix.row AU ⟨n, hn⟩ = Matrix.row A2 ⟨n, h2⟩ := by
                have : AU ⟨n, hn⟩ = A2 ⟨n, h2⟩ := by
                  funext c; rfl
                simpa [Matrix.row_def] using this
              have hm : Matrix.row A2 ⟨n, h2⟩ ∈ T :=
                Submodule.subset_span ⟨⟨n, h2⟩, rfl⟩
              have hmSup : Matrix.row A2 ⟨n, h2⟩ ∈ S ⊔ T :=
                (show T ≤ S ⊔ T from le_sup_right) hm
              simpa [hrow]
                using hmSup
        · 
      
      
          have hle : S ≤ U ∧ T ≤ U :=
            ⟨incl1, incl2⟩
          exact sup_le hle.1 hle.2
  
      have h_rank_A1 : A1.rank = Module.finrank ℝ S := by
        simpa using (Matrix.rank_eq_finrank_span_row (R:=ℝ) (A:=A1))
      have h_rank_A2 : A2.rank = Module.finrank ℝ T := by
        simpa using (Matrix.rank_eq_finrank_span_row (R:=ℝ) (A:=A2))
      have h_rank_AU : AU.rank = Module.finrank ℝ U := by
        simpa using (Matrix.rank_eq_finrank_span_row (R:=ℝ) (A:=AU))
  
  
  
      have hSfin : (Set.range A1.row).Finite := Set.finite_range _
      have hTfin : (Set.range A2.row).Finite := Set.finite_range _
      have hUfin : (Set.range AU.row).Finite := Set.finite_range _
  
      letI : FiniteDimensional ℝ S := by
        simpa [S] using (FiniteDimensional.span_of_finite (K:=ℝ) hSfin)
      letI : FiniteDimensional ℝ T := by
        simpa [T] using (FiniteDimensional.span_of_finite (K:=ℝ) hTfin)
  
      have finrank_sup_eq_ST :
          Module.finrank ℝ ↥(S ⊔ T) + Module.finrank ℝ ↥(S ⊓ T)
            = Module.finrank ℝ ↥S + Module.finrank ℝ ↥T :=
        (Submodule.finrank_sup_add_finrank_inf_eq (K:=ℝ) (s:=S) (t:=T))
  
      have finrank_U_rewrite :
          Module.finrank ℝ ↥U = Module.finrank ℝ ↥(S ⊔ T) := by
        simpa using
          congrArg (fun P : Submodule ℝ (Fin K × Fin M → ℝ) => Module.finrank ℝ ↥P) AU_row_eq_sup
      have finrank_sup_eq :
          Module.finrank ℝ ↥U + Module.finrank ℝ ↥(S ⊓ T)
            = Module.finrank ℝ ↥S + Module.finrank ℝ ↥T := by
        simpa [finrank_U_rewrite] using finrank_sup_eq_ST
      have inf_finrank_zero : Module.finrank ℝ ↥(S ⊓ T) = 0 := by
    
        have hb : Module.finrank ℝ ↥(⊥ : Submodule ℝ (Fin K × Fin M → ℝ)) = 0 :=
          finrank_bot (R:=ℝ) (M:=Fin K × Fin M → ℝ)
        have hrewrite :
            Module.finrank ℝ ↥(S ⊓ T) = Module.finrank ℝ ↥(⊥ : Submodule ℝ (Fin K × Fin M → ℝ)) := by
          simpa using
            congrArg (fun P : Submodule ℝ (Fin K × Fin M → ℝ) => Module.finrank ℝ ↥P) row_inf_bot
        simpa [hrewrite] using hb
      have finrank_sup :
          Module.finrank ℝ ↥U = Module.finrank ℝ ↥S + Module.finrank ℝ ↥T := by
        have hsum := finrank_sup_eq
        simpa [inf_finrank_zero, add_comm, add_left_comm, add_assoc] using hsum
  
      have : AU.rank = A1.rank + A2.rank := by
        simpa [h_rank_A1, h_rank_A2, h_rank_AU] using finrank_sup
  
      simpa [SubmechIndependent, subRank, AU, A1, A2] using this
    have oc_inj {K M N : ℕ} (X : Set (Obs N)) (f : Lat K M → Obs N) (g : Obs N → Lat K M)
        (hf : IsDiffeoWithInv f g X) (z : Lat K M) : Function.Injective (fderiv ℝ f z) := by
      obtain ⟨hfc, hgc, hr, hgf⟩ := hf
      have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
        (hfc.differentiable one_ne_zero z).hasFDerivAt
      have hmem : f z ∈ X := hr ▸ ⟨z, rfl⟩
      have hgd : HasFDerivWithinAt g (fderivWithin ℝ g X (f z)) X (f z) :=
        ((hgc.differentiableOn one_ne_zero) (f z) hmem).hasFDerivWithinAt
      have hcomp := hgd.comp_hasFDerivAt z hfd (Filter.Eventually.of_forall fun x => hr ▸ ⟨x, rfl⟩)
      have hid : g ∘ f = id := funext hgf
      rw [hid] at hcomp
      have huniq := hcomp.unique (hasFDerivAt_id z)
      intro u v huv
      have := congrArg (fun L => L u) huniq
      have h2 := congrArg (fun L => L v) huniq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
      rw [← this, ← h2, huv]
    have mechanism_rank_eq_slot_dim {K M N : ℕ} (hM : 0 < M)
        (X : Set (Obs N)) (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) :
        ∀ (z : Lat K M) (k : Fin K), subRank f z (indexSet f z k) = M := by
      intro z k
      classical
      set S := indexSet f z k with hS
      set J := jac f z with hJ
      set A := J.submatrix (fun n : S => (n : Fin N)) id with hA
      set B : Matrix S (Fin M) ℝ := Matrix.of fun n m => A n (k, m) with hB
      set E : Matrix (Fin M) (Fin K × Fin M) ℝ := Matrix.of fun m c => if c.1 = k ∧ c.2 = m then 1 else 0 with hE
      set E' : Matrix (Fin K × Fin M) (Fin M) ℝ := Matrix.of fun c m => if c.1 = k ∧ c.2 = m then 1 else 0 with hE'
      have hzero : ∀ n : S, ∀ j m, j ≠ k → A n (j, m) = 0 := by
        intro n j m hjk
        have hn : (n : Fin N) ∈ indexSet f z k := n.2
        have hnj : (n : Fin N) ∉ indexSet f z j := fun h =>
          Set.disjoint_left.mp (hfc z k j (Ne.symm hjk)) hn h
        simp only [indexSet, Set.mem_ofPred_eq, not_not] at hnj
        have := congrFun hnj m
        simpa [slotGrad, hA, hJ] using this
      have hAB : A = B * E := by
        ext n ⟨j, m'⟩
        rw [Matrix.mul_apply]; simp only [hB, hE, Matrix.of_apply]
        by_cases hjk : j = k
        · subst hjk
          rw [Finset.sum_eq_single m']
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · rw [hzero n j m' hjk]
          simp [hjk]
      have hBA : B = A * E' := by
        ext n m
        rw [Matrix.mul_apply]; simp only [hB, hE', Matrix.of_apply]
        rw [Finset.sum_eq_single (k, m)]
        · simp
        · rintro ⟨j, m'⟩ _ hb
          by_cases h : j = k ∧ m' = m
          · exact absurd (by rw [h.1, h.2]) hb
          · simp [h]
        · simp
      have hinj : Function.Injective B.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        have hv' : ∀ n : S, ∑ m, B n m * v m = 0 := fun n => by
          have := congrFun hv n
          simpa [Matrix.mulVec, dotProduct] using this
        set w : Lat K M := Pi.single k v with hw
        have hwsum : w = ∑ m, v m • (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M) := by
          funext j m
          rw [Finset.sum_apply, Finset.sum_apply]
          simp only [hw, Pi.smul_apply, smul_eq_mul]
          by_cases hj : j = k
          · subst hj; simp [Pi.single_apply]
          · simp [hj]
        have hDw : fderiv ℝ f z w = 0 := by
          funext n
          rw [hwsum, map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          by_cases hn : n ∈ S
          · have := hv' ⟨n, hn⟩
            simpa [hB, hA, hJ, jac, mul_comm, Matrix.of_apply] using this
          · have hn' : slotGrad f z n k = 0 := by
              simpa [hS, indexSet] using hn
            refine Finset.sum_eq_zero fun m _ => ?_
            have := congrFun hn' m
            simp only [slotGrad, jac, Pi.zero_apply] at this
            rw [this, mul_zero]
        have hw0 : w = 0 := oc_inj X f g hf z (by rw [hDw, map_zero])
        funext m
        have := congrFun (congrFun hw0 k) m
        simpa [hw] using this
      have hrB : B.rank = M := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]; simp
      have h1 : A.rank ≤ M := by
        rw [hAB]; exact (Matrix.rank_mul_le_left _ _).trans hrB.le
      have h2 : M ≤ A.rank := by
        calc M = B.rank := hrB.symm
          _ ≤ A.rank := by rw [hBA]; exact Matrix.rank_mul_le_left _ _
      show A.rank = M
      omega
    have indicator_single_eq {K M : ℕ} (b : Fin K × Fin M) :
      (fun (j : Fin K) (m : Fin M) => if j = b.1 ∧ m = b.2 then (1 : ℝ) else 0)
      = Pi.single b.1 (Pi.single b.2 (1 : ℝ)) := by
      funext j m
      classical
      by_cases hj : j = b.1
      · subst hj
        by_cases hm : m = b.2
        · subst hm; simp [Pi.single]
        · simp [Pi.single, hm]
      · simp [Pi.single, hj]
    have map_univ_sum_smul
      {ι : Type} [Fintype ι]
      {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (ψ : E →L[ℝ] F) (a : ι → ℝ) (v : ι → E) :
      ψ (∑ i, a i • v i) = ∑ i, a i • ψ (v i) := by
      classical
      simpa [map_smul] using
        (ContinuousLinearMap.map_sum ψ (fun i => a i • v i) (Finset.univ))
    let Pair (K M : ℕ) := (Fin K × Fin M) → ℝ
    let curryLM (K M : ℕ) :
      Lat K M →ₗ[ℝ] Pair K M :=
    { toFun := fun x => fun p => x p.1 p.2
      map_add' := by intro x y; funext p; rfl
      map_smul' := by intro a x; funext p; rfl }
    let uncurryLM (K M : ℕ) :
      Pair K M →ₗ[ℝ] Lat K M :=
    { toFun := fun y => fun k m => y (k, m)
      map_add' := by intro y₁ y₂; funext k m; rfl
      map_smul' := by intro a y; funext k m; rfl }
    let projS {N : ℕ} (S : Set (Fin N)) : Obs N →ₗ[ℝ] (S → ℝ) := {
      toFun := fun y s => y (s : Fin N)
      map_add' := by intro y₁ y₂; funext s; simp
      map_smul' := by intro a y; funext s; simp }
    have nested_eval_eq_pair_eval
      {K M : ℕ} (c : Fin K × Fin M) (k : Fin K) (m : Fin M) :
      ((Pi.single (M := fun _ : Fin K => (Fin M → ℝ)) c.1
          (Pi.single (M := fun _ : Fin M => ℝ) c.2 (1 : ℝ))) k) m
        = (Pi.single (M := fun _ : Fin K × Fin M => ℝ) c (1 : ℝ)) (k, m) := by
      classical
      by_cases hk : k = c.1
      · by_cases hm : m = c.2
        · subst hk; subst hm; simp [Pi.single_apply]
        · subst hk
          have hpair : (c.1, m) ≠ c := by
            intro h; exact hm ((Prod.ext_iff.mp h).2)
          simp [Pi.single_apply, hpair, hm, Prod.mk.injEq]
      ·
        have hpair : (k, m) ≠ c := by
          intro h; exact hk ((Prod.ext_iff.mp h).1)
        simp [Pi.single_apply, hpair, hk, Prod.mk.injEq]
    have uncurry_basisFun_eq_nested'
      (K M : ℕ) (c : Fin K × Fin M) :
      (uncurryLM K M) ((Pi.basisFun ℝ (Fin K × Fin M)) c)
        = (Pi.single (M := fun _ : Fin K => (Fin M → ℝ)) c.1
            (Pi.single (M := fun _ : Fin M => ℝ) c.2 (1 : ℝ))) := by
      classical
      funext k m
      simpa [uncurryLM, Pi.basisFun_apply] using
        (nested_eval_eq_pair_eval (K := K) (M := M) c k m).symm
    have nested_eq_uncurry_single
      (K M : ℕ) (c : Fin K × Fin M) :
      (fun k m =>
        ((Pi.single (M := fun _ : Fin K => (Fin M → ℝ)) c.1
          (Pi.single (M := fun _ : Fin M => ℝ) c.2 (1 : ℝ))) k) m)
        = (uncurryLM K M) (Pi.single (M := fun _ : Fin K × Fin M => ℝ) c (1 : ℝ)) := by
      classical
      funext k m
      simpa [uncurryLM] using
        (nested_eval_eq_pair_eval (K := K) (M := M) c k m)
    have jac_submatrix_eq_toMatrix_comp
      (K M N : ℕ) (f : Lat K M → Obs N) (z : Lat K M) (S : Set (Fin N)) :
      (ObjectCentric.jac f z).submatrix (fun s : S => (s : Fin N)) id
        = LinearMap.toMatrix (Pi.basisFun ℝ (Fin K × Fin M)) (Pi.basisFun ℝ S)
            ((projS S) ∘ₗ (fderiv ℝ f z).toLinearMap ∘ₗ (uncurryLM K M)) := by
      classical
      ext s c
      simp [Matrix.submatrix, LinearMap.toMatrix_apply, projS,
            LinearMap.comp_apply, uncurry_basisFun_eq_nested', nested_eq_uncurry_single,
            ObjectCentric.jac, Pi.basisFun_repr]
    have comp_curry_uncurry_id_pair (K M : ℕ) :
      (curryLM K M).comp (uncurryLM K M) = LinearMap.id := by
      ext p q
      rfl
    have comp_uncurry_curry_id_lat (K M : ℕ) :
      (uncurryLM K M).comp (curryLM K M) = LinearMap.id := by
      ext z k m
      rfl
    have subRank_le {K M N : ℕ} {X : Set (Obs N)} {a b : Lat K M → Obs N} {e : Obs N → Lat K M}
        {d : Obs N → Lat K M} (ha : IsDiffeoWithInv a d X)
        (hb : IsDiffeoWithInv b e X) (z : Lat K M) (S : Set (Fin N)) :
        subRank a z S ≤ subRank b (e (a z)) S := by
      let t := e ∘ a
      have ht : ContDiff ℝ 1 t := hb.2.1.comp_contDiff ha.1 fun w => ha.2.2.1 ▸ ⟨w,rfl⟩
      have hr : b ∘ t = a := by
        funext w
        obtain ⟨v,hv⟩ : a w ∈ Set.range b := by rw [hb.2.2.1, ← ha.2.2.1]; exact ⟨w,rfl⟩
        change b (e (a w)) = a w
        rw [← hv, hb.2.2.2]
      have he := ((hb.1.differentiable one_ne_zero (t z)).hasFDerivAt.comp z
        (ht.differentiable one_ne_zero z).hasFDerivAt)
      rw [hr] at he
      let U := uncurryLM K M
      let C := curryLM K M
      let B := Pi.basisFun ℝ (Fin K × Fin M)
      let D := Pi.basisFun ℝ S
      let P := projS S
      let T := C ∘ₗ (fderiv ℝ t z).toLinearMap ∘ₗ U
      let Q := P ∘ₗ (fderiv ℝ b (t z)).toLinearMap ∘ₗ U
      have eqL : P ∘ₗ (fderiv ℝ a z).toLinearMap ∘ₗ U = Q.comp T := by
        rw [he.fderiv]
        rfl
      unfold subRank
      rw [jac_submatrix_eq_toMatrix_comp, jac_submatrix_eq_toMatrix_comp]
      change (LinearMap.toMatrix B D (P ∘ₗ (fderiv ℝ a z).toLinearMap ∘ₗ U)).rank ≤
        (LinearMap.toMatrix B D Q).rank
      rw [eqL, LinearMap.toMatrix_comp B B D]
      exact Matrix.rank_mul_le_left _ _
    have jacobian_rank_equality {K M N : ℕ} (hM : 0 < M) (Y : Set (Obs N))
        (a : Lat K M → Obs N) (d : Obs N → Lat K M) (ha : IsDiffeoWithInv a d Y)
        (b : Lat K M → Obs N) (e : Obs N → Lat K M) (hb : IsDiffeoWithInv b e Y)
        (z : Lat K M) (S : Set (Fin N)) (_ : S.Nonempty) :
        subRank a z S = subRank b (e (a z)) S := by
      have haX : a z ∈ Set.range b := by rw [hb.2.2.1, ← ha.2.2.1]; exact ⟨z,rfl⟩
      obtain ⟨v,hv⟩ := haX
      apply le_antisymm (subRank_le ha hb z S)
      have hrev := subRank_le hb ha (e (a z)) S
      have hbe : b (e (a z)) = a z := by rw [← hv, hb.2.2.2]
      rwa [hbe, ha.2.2.2] at hrev
    have inferred_slot_depends_on_some_slot {K M N : ℕ} (hM : 0 < M) (X : Set (Obs N))
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        ∀ (z : Lat K M) (i : Fin K), ∃ j : Fin K, slotBlock (fun w => ghat (f w)) z j i ≠ 0 := by
      classical
      intro z i
  
      let h : Lat K M → Lat K M := fun w => ghat (f w)
  
      by_contra hneg
      push_neg at hneg
  
      have hzeroBlocks : ∀ j : Fin K, slotBlock h z j i = 0 := hneg
  
      let b : Fin M := ⟨0, hM⟩
  
      let v : Lat K M := Pi.single i (Pi.single b 1)
      have hv_ne : v ≠ 0 := by
        intro hv
        have : v i b = 1 := by simp [v]
        have : (0 : ℝ) = 1 := by simpa [hv]
        exact zero_ne_one this
  
      have h_dv_zero : fderiv ℝ h z v = 0 := by
        funext j a
    
        have : slotBlock h z j i a b = 0 := by
          simpa using congrArg (fun M => M a b) (hzeroBlocks j)
        simpa [slotBlock, v] using this
  
      have hLh_id : (fun w => g (fhat (h w))) = (fun w => w) := by
        funext w
        have hwX : fhat (h w) ∈ X := by
      
          have : fhat (h w) ∈ Set.range fhat := ⟨h w, rfl⟩
          simpa [hhat.2.2] using this
    
        have : fhat (h w) = f w := by
      
          have hwXfhat : f w ∈ Set.range fhat := by
            have : f w ∈ Set.range f := ⟨w, rfl⟩
            have hwXf : f w ∈ X := by simpa [hf.2.2] using this
            simpa [hhat.2.2] using hwXf
          rcases hwXfhat with ⟨y, hy⟩
          calc
            fhat (h w) = fhat (ghat (f w)) := rfl
            _ = fhat (ghat (fhat y)) := by simpa [hy]
            _ = fhat y := by simpa [hhat.2.2.2 y]
            _ = f w := by simpa [hy]
        simpa [this, hf.2.2.2]
  
      have h_deriv_id : fderiv ℝ (fun w : Lat K M => g (fhat (h w))) z v = v := by
    
        simpa [hLh_id]
  
  
      have h_memX : f z ∈ X := by
        have : f z ∈ Set.range f := ⟨z, rfl⟩
        simpa [hf.2.2] using this
  
      have h_cont_f : ContDiff ℝ 1 f := hf.1
      have h_cont_fhat : ContDiff ℝ 1 fhat := hhat.1
      have h_contWithin_ghat : ContDiffWithinAt ℝ 1 ghat X (f z) :=
        (hhat.2.1.contDiffWithinAt (h_memX))
      have h_contAt_f : ContDiffAt ℝ 1 f z := h_cont_f.contDiffAt
      have h_diffAt_f : DifferentiableAt ℝ f z := h_contAt_f.differentiableAt (by decide)
      have h_hasAt_f : HasFDerivAt f (fderiv ℝ f z) z := h_diffAt_f.hasFDerivAt
      have h_contAt_fhat : ContDiffAt ℝ 1 fhat (h z) := h_cont_fhat.contDiffAt
      have h_diffAt_fhat : DifferentiableAt ℝ fhat (h z) := h_contAt_fhat.differentiableAt (by decide)
      have h_hasAt_fhat : HasFDerivAt fhat (fderiv ℝ fhat (h z)) (h z) := h_diffAt_fhat.hasFDerivAt
      have h_diffWithin_ghat : DifferentiableWithinAt ℝ ghat X (f z) :=
        h_contWithin_ghat.differentiableWithinAt (by decide)
      have h_hasWithin_ghat : HasFDerivWithinAt ghat (fderivWithin ℝ ghat X (f z)) X (f z) :=
        h_diffWithin_ghat.hasFDerivWithinAt
      have h_contWithin_g : ContDiffWithinAt ℝ 1 g X (fhat (h z)) := (hf.2.1.contDiffWithinAt (by
    
        have : fhat (h z) ∈ Set.range fhat := ⟨h z, rfl⟩
        simpa [hhat.2.2] using this))
      have h_diffWithin_g : DifferentiableWithinAt ℝ g X (fhat (h z)) :=
        h_contWithin_g.differentiableWithinAt (by decide)
      have h_hasWithin_g : HasFDerivWithinAt g (fderivWithin ℝ g X (fhat (h z))) X (fhat (h z)) :=
        h_diffWithin_g.hasFDerivWithinAt
  
      have h_event_X : ∀ᶠ x' in nhds z, f x' ∈ X :=
        Eventually.of_forall (fun x' => by
          have : f x' ∈ Set.range f := ⟨x', rfl⟩
          simpa [hf.2.2] using this)
      have h_hasAt_h : HasFDerivAt h (((fderivWithin ℝ ghat X (f z)) ∘L (fderiv ℝ f z))) z :=
        HasFDerivWithinAt.comp_hasFDerivAt (f:=f) (x:=z) (g:=ghat)
          (g':=fderivWithin ℝ ghat X (f z)) (t:=X) h_hasWithin_ghat h_hasAt_f h_event_X
      have h_event_X2 : ∀ᶠ y in nhds (h z), fhat y ∈ X :=
        Eventually.of_forall (fun y => by
          have : fhat y ∈ Set.range fhat := ⟨y, rfl⟩
          simpa [hhat.2.2] using this)
      have h_hasAt_L : HasFDerivAt (fun w => g (fhat w))
          (((fderivWithin ℝ g X (fhat (h z))) ∘L (fderiv ℝ fhat (h z)))) (h z) :=
        HasFDerivWithinAt.comp_hasFDerivAt (f:=fhat) (x:=(h z)) (g:=g)
          (g':=fderivWithin ℝ g X (fhat (h z))) (t:=X) h_hasWithin_g h_hasAt_fhat h_event_X2
      have h_comp := h_hasAt_L.comp z h_hasAt_h
  
      have hv0' :
          fderiv ℝ (fun w => g (fhat (h w))) z v = 0 := by
    
        have h_fderiv_comp := (h_hasAt_L.comp z h_hasAt_h).fderiv
        have h_fderiv_h := h_hasAt_h.fderiv
    
        have : (((fderivWithin ℝ g X (fhat (h z))).comp (fderiv ℝ fhat (h z))).comp
                ((fderivWithin ℝ ghat X (f z)).comp (fderiv ℝ f z))) v = 0 := by
      
          have : ((fderivWithin ℝ ghat X (f z)).comp (fderiv ℝ f z)) v = (fderiv ℝ h z) v := by
            simpa [h_fderiv_h] using rfl
      
          simpa [this, h_dv_zero]
    
        simpa [Function.comp] using congrArg (fun L => L v) h_fderiv_comp ▸ this
  
      have : v = 0 := by
        simpa [h_deriv_id] using hv0'
      exact hv_ne this
    let H {K M N : ℕ} (f : Lat K M → Obs N) (ghat : Obs N → Lat K M) : Lat K M → Lat K M :=
      fun z => ghat (f z)
    have mem_X_of_f {K M N : ℕ} {X : Set (Obs N)} {f : Lat K M → Obs N} {g : Obs N → Lat K M}
        (hf : IsDiffeoWithInv f g X) (z : Lat K M) : f z ∈ X := by
      have : f z ∈ Set.range f := ⟨z, rfl⟩
      simpa [hf.2.2.1] using this
    have fhat_H_eq_f {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (z : Lat K M) : fhat (H f ghat z) = f z := by
      have hxX : f z ∈ X := mem_X_of_f hf z
      have hxR : f z ∈ Set.range fhat := by simpa [hhat.2.2.1] using hxX
      rcases hxR with ⟨y, hy⟩
      calc
        fhat (H f ghat z) = fhat (ghat (f z)) := rfl
        _ = fhat (ghat (fhat y)) := by simpa [hy]
        _ = fhat y := by simpa [hhat.2.2.2 y]
        _ = f z := by simpa [hy]
    have mechanism_rank {K M N : ℕ} (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (z : Lat K M) (k : Fin K) :
        subRank f z (indexSet f z k) = M :=
      mechanism_rank_eq_slot_dim hM X f g hf hfc z k
    have subRank_empty {K M N : ℕ} (f : Lat K M → Obs N) (z : Lat K M) :
        subRank f z (∅ : Set (Fin N)) = 0 := by
      classical
      unfold subRank
      apply le_antisymm
      · have : Fintype.card (∅ : Set (Fin N)) = 0 := by simp
        have h := Matrix.rank_le_card_height
          (A := (jac f z).submatrix (fun n : (∅ : Set (Fin N)) => (n : Fin N)) id)
        simpa [this] using h
      · exact Nat.zero_le _
    have slotGrad_eq_zero_of_mem_index_ne {K M N : ℕ}
        (f : Lat K M → Obs N) (hfc : IsCompositional f)
        (z : Lat K M) (k j : Fin K) (hj : j ≠ k) (n : Fin N)
        (hn : n ∈ indexSet f z k) : slotGrad f z n j = 0 := by
      have hd := hfc z k j (Ne.symm hj)
      have : n ∉ indexSet f z j := Set.disjoint_left.mp hd hn
      by_contra hne
      exact this (by simpa [indexSet] using hne)
    have subRank_le_M_of_subset_index {K M N : ℕ}
        (f : Lat K M → Obs N) (hfc : IsCompositional f)
        (z : Lat K M) (k : Fin K) (S : Set (Fin N)) (hS : S ⊆ indexSet f z k) :
        subRank f z S ≤ M := by
      classical
      let A : Matrix S (Fin K × Fin M) ℝ :=
        (jac f z).submatrix (fun n : S => (n : Fin N)) id
      let Ak : Matrix S (Fin M) ℝ := fun n m => A n (k, m)
      let P : Matrix (Fin M) (Fin K × Fin M) ℝ := fun m c =>
        if c.1 = k ∧ c.2 = m then (1 : ℝ) else 0
      have hfac : A = Ak * P := by
        ext n c
        rw [Matrix.mul_apply]
    
        dsimp [Ak, A, P]
        by_cases h1 : c.1 = k
        · have hsum :
              (∑ m : Fin M,
                  jac f z (↑n) (k, m) * (if c.1 = k ∧ c.2 = m then (1 : ℝ) else 0))
                = jac f z (↑n) (k, c.2) := by
            rw [Fintype.sum_eq_single c.2]
            · simp [h1]
            · intro m hm
              simp [h1, show ¬ c.2 = m from fun h => hm h.symm]
          have hL : jac f z (↑n) c = jac f z (↑n) (k, c.2) := by
            rcases c with ⟨c1, c2⟩
            change jac f z (↑n) (c1, c2) = jac f z (↑n) (k, c2)
            simp only at h1
            subst h1
            rfl
          exact hL.trans hsum.symm
        · have hnI : (↑n : Fin N) ∈ indexSet f z k := hS n.property
          have hz := slotGrad_eq_zero_of_mem_index_ne f hfc z k c.1 h1 (↑n) hnI
          have hL : jac f z (↑n) c = 0 := by
            simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v c.2) hz
          rw [hL]
          exact Eq.symm (Finset.sum_eq_zero (fun m _ => by simp [h1]))
      have hle : A.rank ≤ Ak.rank := by
        simpa [hfac] using Matrix.rank_mul_le_left Ak P
      have hAk : Ak.rank ≤ M := by
        simpa [Fintype.card_fin] using Matrix.rank_le_card_width (A:=Ak)
      simpa [subRank] using le_trans hle hAk
    have exists_index_intersection {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (j : Fin K) :
        ∃ i : Fin K, (indexSet fhat (H f ghat z) j ∩ indexSet f z i).Nonempty := by
      classical
      by_contra hnone
      push_neg at hnone
  
      let zhat : Lat K M := H f ghat z
      let S : Set (Fin N) := indexSet fhat zhat j
      have hdisj : ∀ i, indexSet fhat zhat j ∩ indexSet f z i = ∅ := by
        intro i
        simpa [zhat, S] using hnone i
      have hrow0 : ∀ (n : Fin N), n ∈ S → ∀ c : Fin K × Fin M, jac f z n c = 0 := by
        intro n hn c
        have : slotGrad f z n c.1 = 0 := by
          by_contra hne
          have hine : n ∈ indexSet f z c.1 := by simpa [indexSet] using hne
          have hinter : n ∈ indexSet fhat zhat j ∩ indexSet f z c.1 := ⟨hn, hine⟩
          have : n ∈ (∅ : Set (Fin N)) := by simpa [hdisj c.1] using hinter
          exact this.elim
        simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v c.2) this
      have hrankf : subRank f z S = 0 := by
        have : (jac f z).submatrix (fun n : S => (n : Fin N)) id = 0 := by
          ext n c; exact hrow0 (n : Fin N) n.property c
        simpa [subRank, this]
      have hrankfhat : subRank fhat zhat S = M :=
        mechanism_rank hM (X:=X) fhat ghat hhat hfhatc zhat j
      by_cases hSne : S.Nonempty
      · have hEq := jacobian_rank_equality hM X f g hf fhat ghat hhat z S hSne
        have hM0 : M = 0 := by
          have := hrankfhat.symm.trans (hEq.symm.trans hrankf)
          simpa using this
        have : ¬ 0 < M := by simpa [hM0]
        exact this hM
      · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
        have hz0 : subRank fhat zhat S = 0 := by simpa [hSempty] using subRank_empty fhat zhat
        have hM0 : M = 0 := by
          simpa [hz0] using hrankfhat.symm
        have : ¬ 0 < M := by simpa [hM0]
        exact this hM


    let meet {K M N : ℕ} (f : Lat K M → Obs N) (fhat : Lat K M → Obs N)
        (z zhat : Lat K M) (i j : Fin K) : Set (Fin N) :=
      indexSet fhat zhat j ∩ indexSet f z i


    let meetCompl {K M N : ℕ} (f : Lat K M → Obs N) (fhat : Lat K M → Obs N)
        (z zhat : Lat K M) (i j : Fin K) : Set (Fin N) :=
      indexSet f z i \ indexSet fhat zhat j
    have meet_union_compl {K M N : ℕ} (f : Lat K M → Obs N) (fhat : Lat K M → Obs N)
        (z zhat : Lat K M) (i j : Fin K) :
        meet f fhat z zhat i j ∪ meetCompl f fhat z zhat i j = indexSet f z i := by
      ext n; constructor
      · intro hn
        cases hn with
        | inl h => exact h.2
        | inr h => exact h.1
      · intro hn
        by_cases hj : n ∈ indexSet fhat zhat j
        · exact Or.inl ⟨hj, hn⟩
        · exact Or.inr ⟨hn, hj⟩
    have meet_disjoint_compl {K M N : ℕ} (f : Lat K M → Obs N) (fhat : Lat K M → Obs N)
        (z zhat : Lat K M) (i j : Fin K) :
        Disjoint (meet f fhat z zhat i j) (meetCompl f fhat z zhat i j) := by
      refine Set.disjoint_left.mpr ?_
      intro n hn hm
      exact hm.2 hn.1
    have meetCompl_nonempty_of_two_meets {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (j : Fin K) (i i' : Fin K) (hii : i ≠ i')
        (hne_i : (meet f fhat z (H f ghat z) i j).Nonempty)
        (hne_i' : (meet f fhat z (H f ghat z) i' j).Nonempty) :
        (meetCompl f fhat z (H f ghat z) i j).Nonempty := by
      classical
      let zhat := H f ghat z
      by_contra hempty
      have hCempty : meetCompl f fhat z zhat i j = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hempty
  
      have hsub : indexSet f z i ⊆ indexSet fhat zhat j := by
        intro n hn
        have : n ∈ meet f fhat z zhat i j ∪ meetCompl f fhat z zhat i j := by
          simpa [meet_union_compl] using hn
        cases this with
        | inl h => exact h.1
        | inr h =>
          have : n ∈ (∅ : Set (Fin N)) := by simpa [hCempty] using h
          exact this.elim
  
      let A : Set (Fin N) := indexSet f z i ∪ meet f fhat z zhat i' j
      have hAsub : A ⊆ indexSet fhat zhat j := by
        intro n hn
        cases hn with
        | inl h => exact hsub h
        | inr h => exact h.1
  
      have hleM : subRank fhat zhat A ≤ M :=
        subRank_le_M_of_subset_index fhat hfhatc zhat j A hAsub
  
      have hAne : A.Nonempty := by
        rcases hne_i with ⟨n, hn⟩
        exact ⟨n, Or.inl hn.2⟩
      have hEq : subRank f z A = subRank fhat zhat A :=
        jacobian_rank_equality hM X f g hf fhat ghat hhat z A hAne
  
      have hmeet_sub : meet f fhat z zhat i' j ⊆ indexSet f z i' := fun _ h => h.2
      have hdis : Disjoint (indexSet f z i) (meet f fhat z zhat i' j) := by
        refine Set.disjoint_left.mpr ?_
        intro n hni hnm
        have : n ∈ indexSet f z i ∩ indexSet f z i' := ⟨hni, hnm.2⟩
        have hd := hfc z i i' hii
        exact (Set.disjoint_left.mp hd) this.1 this.2
      have hmeet_ne : (meet f fhat z zhat i' j).Nonempty := hne_i'
      have hIi_ne : (indexSet f z i).Nonempty := by
        rcases hne_i with ⟨n, hn⟩; exact ⟨n, hn.2⟩
      have hInd :
          SubmechIndependent f z (indexSet f z i) (meet f fhat z zhat i' j) :=
        submechanisms_distinct_mechanisms_independent hM X f g hf hfc
          (indexSet f z i) (meet f fhat z zhat i' j) hIi_ne hmeet_ne z i
          (fun _ h => h)
          (Set.disjoint_iff_inter_eq_empty.mp hdis.symm)
      have hrankIi : subRank f z (indexSet f z i) = M :=
        mechanism_rank hM (X:=X) f g hf hfc z i
      have hsum :
          subRank f z A =
            subRank f z (indexSet f z i) + subRank f z (meet f fhat z zhat i' j) := by
        simpa [A, SubmechIndependent] using hInd
      have hpos : 0 < subRank f z (meet f fhat z zhat i' j) := by
        rcases hmeet_ne with ⟨n0, hn0⟩
        have hsg : slotGrad f z n0 i' ≠ 0 := by simpa [indexSet] using hn0.2
        rcases Function.ne_iff.mp hsg with ⟨m0, hm0⟩
        let B := (jac f z).submatrix (fun n : meet f fhat z zhat i' j => (n : Fin N)) id
        have hentry : B ⟨n0, hn0⟩ (i', m0) ≠ 0 := by
          simpa [B, slotGrad, Matrix.submatrix_apply] using hm0
    
        have hcol : B.col (i', m0) ≠ 0 := by
          intro hc
          have : B ⟨n0, hn0⟩ (i', m0) = 0 := by
            simpa [Matrix.col] using congrArg (fun v : _ → ℝ => v ⟨n0, hn0⟩) hc
          exact hentry this
        have : 0 < Module.finrank ℝ (LinearMap.range (B.mulVecLin)) := by
          have hmem : B.col (i', m0) ∈ LinearMap.range B.mulVecLin := by
            refine ⟨Pi.single (i', m0) (1 : ℝ), ?_⟩
            ext r
            simp [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.col, dotProduct,
              Pi.single_apply]
          have hne0 : (⟨B.col (i', m0), hmem⟩ : LinearMap.range B.mulVecLin) ≠ 0 := by
            intro h
            apply hcol
            simpa using congrArg Subtype.val h
          haveI : Nontrivial (LinearMap.range B.mulVecLin) := ⟨⟨_, 0, hne0⟩⟩
          exact Module.finrank_pos_iff.mpr inferInstance
        simpa [subRank, B, Matrix.rank] using this
      have hgt : M < subRank f z A := by
        rw [hsum, hrankIi]
        exact Nat.lt_add_of_pos_right hpos
      have h2 : M < subRank fhat zhat A := by simpa [hEq] using hgt
      exact (not_lt_of_ge hleM) h2
    have unique_index_intersection {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (j : Fin K) :
        ∃! i : Fin K, (indexSet fhat (H f ghat z) j ∩ indexSet f z i).Nonempty := by
      classical
      let zhat := H f ghat z
      obtain ⟨i0, hi0⟩ :=
        exists_index_intersection hM (X:=X) f g hf hfc ghat fhat hhat hfhatc z j
      refine ⟨i0, hi0, ?_⟩
      intro i1 hi1
      by_contra hne
  
      have hC0 :=
        meetCompl_nonempty_of_two_meets hM (X:=X) f g hf hfc ghat fhat hhat hfhatc
          z j i0 i1 (Ne.symm hne) hi0 hi1
      have hC1 :=
        meetCompl_nonempty_of_two_meets hM (X:=X) f g hf hfc ghat fhat hhat hfhatc
          z j i1 i0 hne hi1 hi0
  
      have hO1 : (meet f fhat z zhat i0 j).Nonempty := by simpa [meet] using hi0
      have hO2 : (meetCompl f fhat z zhat i0 j).Nonempty := hC0
      have hdis := meet_disjoint_compl f fhat z zhat i0 j
      have hunion := meet_union_compl f fhat z zhat i0 j
      have hDep : SubmechDependent f z (meet f fhat z zhat i0 j) (meetCompl f fhat z zhat i0 j) :=
        hfi z i0 (meet f fhat z zhat i0 j) (meetCompl f fhat z zhat i0 j) hO1 hO2 hdis hunion
  
      have hEq1 : subRank f z (meet f fhat z zhat i0 j) =
          subRank fhat zhat (meet f fhat z zhat i0 j) :=
        jacobian_rank_equality hM X f g hf fhat ghat hhat z _ hO1
      have hEq2 : subRank f z (meetCompl f fhat z zhat i0 j) =
          subRank fhat zhat (meetCompl f fhat z zhat i0 j) :=
        jacobian_rank_equality hM X f g hf fhat ghat hhat z _ hO2
      have hEqU : subRank f z (indexSet f z i0) =
          subRank fhat zhat (indexSet f z i0) :=
        jacobian_rank_equality hM X f g hf fhat ghat hhat z _ (by
          rcases hi0 with ⟨n, hn⟩; exact ⟨n, hn.2⟩)
  
      have hmeet_sub : meet f fhat z zhat i0 j ⊆ indexSet fhat zhat j := fun _ h => h.1
      have hcompl_dis : meetCompl f fhat z zhat i0 j ∩ indexSet fhat zhat j = ∅ := by
        ext n; constructor
        · intro hn
          exact (hn.1.2 hn.2).elim
        · intro hn; exact hn.elim
      have hIndHat :
          SubmechIndependent fhat zhat (meet f fhat z zhat i0 j) (meetCompl f fhat z zhat i0 j) :=
        submechanisms_distinct_mechanisms_independent hM X fhat ghat hhat hfhatc
          (meet f fhat z zhat i0 j) (meetCompl f fhat z zhat i0 j) hO1 hO2 zhat j
          hmeet_sub hcompl_dis
  
  
      have hsumHat :
          subRank fhat zhat (indexSet f z i0) =
            subRank fhat zhat (meet f fhat z zhat i0 j) +
              subRank fhat zhat (meetCompl f fhat z zhat i0 j) := by
        simpa [SubmechIndependent, hunion] using hIndHat
  
      have hDep' : subRank fhat zhat (indexSet f z i0) <
          subRank fhat zhat (meet f fhat z zhat i0 j) +
            subRank fhat zhat (meetCompl f fhat z zhat i0 j) := by
        have : subRank f z (indexSet f z i0) <
            subRank f z (meet f fhat z zhat i0 j) +
              subRank f z (meetCompl f fhat z zhat i0 j) := by
          simpa [SubmechDependent, hunion] using hDep
        simpa [hEqU, hEq1, hEq2] using this
  
      have : subRank fhat zhat (indexSet f z i0) < subRank fhat zhat (indexSet f z i0) := by
        simpa [hsumHat] using hDep'
      exact (lt_irrefl _ this).elim
    have exists_index_intersection_symm {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i : Fin K) :
        ∃ j : Fin K, (indexSet fhat (H f ghat z) j ∩ indexSet f z i).Nonempty := by
      classical
      let zhat := H f ghat z
      by_contra hnone
      push_neg at hnone
      let S := indexSet f z i
      have hdisj : ∀ j, indexSet fhat zhat j ∩ S = ∅ := by
        intro j; simpa [S] using hnone j
      have hrow0 : ∀ n ∈ S, ∀ c : Fin K × Fin M, jac fhat zhat n c = 0 := by
        intro n hn c
        have : slotGrad fhat zhat n c.1 = 0 := by
          by_contra hne
          have hine : n ∈ indexSet fhat zhat c.1 := by simpa [indexSet] using hne
          have : n ∈ indexSet fhat zhat c.1 ∩ S := ⟨hine, hn⟩
          have : n ∈ (∅ : Set (Fin N)) := by simpa [hdisj c.1] using this
          exact this.elim
        simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v c.2) this
      have hrankfhat : subRank fhat zhat S = 0 := by
        have : (jac fhat zhat).submatrix (fun n : S => (n : Fin N)) id = 0 := by
          ext n c; exact hrow0 (n : Fin N) n.property c
        simpa [subRank, this]
      have hrankf : subRank f z S = M :=
        mechanism_rank hM (X:=X) f g hf hfc z i
      by_cases hSne : S.Nonempty
      · have hEq := jacobian_rank_equality hM X f g hf fhat ghat hhat z S hSne
        have hM0 : M = 0 := by
          have := hrankf.symm.trans (hEq.trans hrankfhat)
          simpa using this
        exact absurd hM (by simpa [hM0])
      · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
        have : subRank f z S = 0 := by simpa [hSempty] using subRank_empty f z
        have hM0 : M = 0 := by simpa [this] using hrankf.symm
        exact absurd hM (by simpa [hM0])
    have unique_index_intersection_symm {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i : Fin K) :
        ∃! j : Fin K, (indexSet fhat (H f ghat z) j ∩ indexSet f z i).Nonempty := by
      classical
      let zhat := H f ghat z
      obtain ⟨j0, hj0⟩ :=
        exists_index_intersection_symm hM (X:=X) f g hf hfc ghat fhat hhat hfhatc z i
      refine ⟨j0, hj0, ?_⟩
      intro j1 hj1
      by_contra hne
      let π : Fin K → Fin K := fun j =>
        Classical.choose
          (unique_index_intersection hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc z j).exists
      have hπ : ∀ j, (indexSet fhat zhat j ∩ indexSet f z (π j)).Nonempty := fun j => by
        simpa [zhat] using Classical.choose_spec
          (unique_index_intersection hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc z j).exists
      have hπ_eq : ∀ j i', (indexSet fhat zhat j ∩ indexSet f z i').Nonempty → π j = i' := by
        intro j i' hi'
        exact Eq.symm <|
          (unique_index_intersection hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc z j).unique
            hi' (by simpa [zhat] using hπ j)
      have hπj0 : π j0 = i := hπ_eq j0 i (by simpa [zhat] using hj0)
      have hπj1 : π j1 = i := hπ_eq j1 i (by simpa [zhat] using hj1)
      have hnotinj : ¬ Function.Injective π := by
        intro hinj
        exact hne (hinj (hπj1.trans hπj0.symm))
      have hnotsurj : ¬ Function.Surjective π :=
        fun hsurj => hnotinj ((Finite.injective_iff_surjective (f := π)).2 hsurj)
      obtain ⟨i', hi'⟩ := not_forall.mp hnotsurj
      push_neg at hi'
      obtain ⟨j', hj'⟩ :=
        exists_index_intersection_symm hM (X:=X) f g hf hfc ghat fhat hhat hfhatc z i'
      have : π j' = i' := hπ_eq j' i' (by simpa [zhat] using hj')
      exact hi' j' this
    have contDiff_H {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        ContDiff ℝ 1 (H f ghat) := by
      exact (hhat.2.1.comp_contDiff hf.1) (fun z => by
        have : f z ∈ Set.range f := ⟨z, rfl⟩
        simpa [hf.2.2.1] using this)
    have differentiable_H {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        Differentiable ℝ (H f ghat) :=
      (contDiff_H (X:=X) f g hf ghat fhat hhat).differentiable (by decide)
    let Ginv {K M N : ℕ} (g : Obs N → Lat K M) (fhat : Lat K M → Obs N) : Lat K M → Lat K M :=
      fun zhat => g (fhat zhat)
    have contDiff_Ginv {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        ContDiff ℝ 1 (Ginv g fhat) := by
      exact (hf.2.1.comp_contDiff hhat.1) (fun z => by
        have : fhat z ∈ Set.range fhat := ⟨z, rfl⟩
        simpa [hhat.2.2.1] using this)
    have leftInverse_Ginv_H {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        Function.LeftInverse (Ginv g fhat) (H f ghat) := by
      intro z
      have : fhat (H f ghat z) = f z := fhat_H_eq_f (X:=X) f g hf ghat fhat hhat z
      simpa [Ginv, this] using hf.2.2.2 z
    have rightInverse_Ginv_H {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X) :
        Function.RightInverse (Ginv g fhat) (H f ghat) := by
      intro zhat
      have hxX : fhat zhat ∈ X := by
        have : fhat zhat ∈ Set.range fhat := ⟨zhat, rfl⟩
        simpa [hhat.2.2.1] using this
      have hxR : fhat zhat ∈ Set.range f := by simpa [hf.2.2.1] using hxX
      rcases hxR with ⟨z, hz⟩
      have hg : g (fhat zhat) = z := by simpa [hz] using hf.2.2.2 z
      calc
        H f ghat (Ginv g fhat zhat) = ghat (f (g (fhat zhat))) := rfl
        _ = ghat (f z) := by simp [hg]
        _ = ghat (fhat zhat) := by simp [hz]
        _ = zhat := hhat.2.2.2 zhat
    have fderiv_f_eq_fhat_comp_H {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (z : Lat K M) :
        fderiv ℝ f z =
          (fderiv ℝ fhat (H f ghat z)).comp (fderiv ℝ (H f ghat) z) := by
      have hf_eq : ∀ w, fhat (H f ghat w) = f w := fun w =>
        fhat_H_eq_f (X:=X) f g hf ghat fhat hhat w
      have hH := (differentiable_H (X:=X) f g hf ghat fhat hhat z).hasFDerivAt
      have hF := (hhat.1.differentiable (by decide) (H f ghat z)).hasFDerivAt
      have hcomp := hF.comp z hH
  
      have hcomp' : HasFDerivAt f
          ((fderiv ℝ fhat (H f ghat z)).comp (fderiv ℝ (H f ghat) z)) z := by
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards with w
        exact (hf_eq w).symm
      exact hcomp'.fderiv
    have fderiv_H_single {K M N : ℕ} (f : Lat K M → Obs N) (ghat : Obs N → Lat K M)
        (z : Lat K M) (i : Fin K) (b : Fin M) :
        fderiv ℝ (H f ghat) z (Pi.single i (Pi.single b 1)) =
          fun j a => slotBlock (H f ghat) z j i a b := rfl
    have jac_eq_slotJac_mul_slotBlock_apply {K M N : ℕ} {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (j i : Fin K) (n : Fin N) (hn : n ∈ indexSet fhat (H f ghat z) j)
        (b : Fin M) :
        jac f z n (i, b) =
          ∑ a : Fin M, jac fhat (H f ghat z) n (j, a) * slotBlock (H f ghat) z j i a b := by
      classical
      let zhat := H f ghat z
      have hchain := fderiv_f_eq_fhat_comp_H (X:=X) f g hf ghat fhat hhat z
      have hL : jac f z n (i, b) =
          fderiv ℝ fhat zhat (fderiv ℝ (H f ghat) z (Pi.single i (Pi.single b 1))) n := by
        simpa [jac, zhat] using
          congrArg (fun L : Lat K M →L[ℝ] Obs N => L (Pi.single i (Pi.single b 1)) n) hchain
      let v : Lat K M := fderiv ℝ (H f ghat) z (Pi.single i (Pi.single b 1))
      have hv : v = ∑ j' : Fin K, ∑ a : Fin M,
          (slotBlock (H f ghat) z j' i a b) • Pi.single j' (Pi.single a (1 : ℝ)) := by
        funext j0 a0
        change
          fderiv ℝ (H f ghat) z (Pi.single i (Pi.single b 1)) j0 a0 =
            (∑ j' : Fin K, ∑ a : Fin M,
              (slotBlock (H f ghat) z j' i a b) • Pi.single j' (Pi.single a (1 : ℝ))) j0 a0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Fintype.sum_eq_single j0]
        · simp only [Pi.single_apply, ↓reduceIte]
          rw [Fintype.sum_eq_single a0]
          · simp [Pi.single_apply, slotBlock]
          · intro a hne
            have : a0 ≠ a := Ne.symm hne
            simp [Pi.single_apply, this]
        · intro j' hne
          have : j0 ≠ j' := Ne.symm hne
          simp [Pi.single_apply, this]
      have hmap :
          fderiv ℝ fhat zhat v =
            ∑ j' : Fin K, ∑ a : Fin M,
              slotBlock (H f ghat) z j' i a b •
                fderiv ℝ fhat zhat (Pi.single j' (Pi.single a 1)) := by
        calc
          fderiv ℝ fhat zhat v
              = fderiv ℝ fhat zhat
                  (∑ j' : Fin K, ∑ a : Fin M,
                    slotBlock (H f ghat) z j' i a b •
                      Pi.single j' (Pi.single a (1 : ℝ))) := by rw [hv]
          _ = ∑ j' : Fin K, fderiv ℝ fhat zhat
                  (∑ a : Fin M,
                    slotBlock (H f ghat) z j' i a b •
                      Pi.single j' (Pi.single a (1 : ℝ))) := by simp [map_sum]
          _ = ∑ j' : Fin K, ∑ a : Fin M,
                  slotBlock (H f ghat) z j' i a b •
                    fderiv ℝ fhat zhat (Pi.single j' (Pi.single a 1)) := by
                congr 1; funext j'; simp [map_sum, map_smul]
      have happly := congrArg (fun w : Obs N => w n) hmap
      have hsum :
          fderiv ℝ fhat zhat v n =
            ∑ j' : Fin K, ∑ a : Fin M,
              slotBlock (H f ghat) z j' i a b * jac fhat zhat n (j', a) := by
        simpa [jac, smul_eq_mul, mul_comm] using happly
      have honly :
          (∑ j' : Fin K, ∑ a : Fin M,
              slotBlock (H f ghat) z j' i a b * jac fhat zhat n (j', a))
            = ∑ a : Fin M, slotBlock (H f ghat) z j i a b * jac fhat zhat n (j, a) := by
        have hmem : j ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ j
        refine Finset.sum_eq_single_of_mem j hmem ?_
        intro j' _ hne
        apply Finset.sum_eq_zero
        intro a _
        have hz := slotGrad_eq_zero_of_mem_index_ne fhat hfhatc zhat j j' hne n hn
        have : jac fhat zhat n (j', a) = 0 := by
          simpa [slotGrad] using congrArg (fun vv : Fin M → ℝ => vv a) hz
        simp [this]
      calc
        jac f z n (i, b) = fderiv ℝ fhat zhat v n := hL
        _ = ∑ j' : Fin K, ∑ a : Fin M,
              slotBlock (H f ghat) z j' i a b * jac fhat zhat n (j', a) := hsum
        _ = ∑ a : Fin M, slotBlock (H f ghat) z j i a b * jac fhat zhat n (j, a) := honly
        _ = ∑ a : Fin M, jac fhat zhat n (j, a) * slotBlock (H f ghat) z j i a b := by
              congr 1; funext a; ring
    have eq_zero_of_left_mul_eq_zero_of_rank {M : ℕ}
        {ι : Type} [Fintype ι] (A : Matrix ι (Fin M) ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
        (hA : A.rank = M) (hAB : A * B = 0) : B = 0 := by
      classical
      have hker : LinearMap.ker A.mulVecLin = ⊥ := by
        have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = M := by
          simpa [Matrix.rank] using hA
        have hdom : Module.finrank ℝ (Fin M → ℝ) = M := by simp [Fintype.card_fin]
        have : Module.finrank ℝ ↥(LinearMap.ker A.mulVecLin) = 0 := by
          have := hsum
          simp only [hr, hdom] at this
          omega
        exact Submodule.finrank_eq_zero.mp this
      ext b a
      have hcol : A.mulVec (fun m => B m a) = 0 := by
        ext n
        have hentry := congrArg (fun M : Matrix ι (Fin M) ℝ => M n a) hAB
    
        have : ∑ j, A n j * B j a = 0 := by
          simpa [Matrix.mul_apply] using hentry
        simpa [Matrix.mulVec, dotProduct] using this
      have hvec : (fun m => B m a) = 0 := by
        have : (fun m => B m a) ∈ LinearMap.ker A.mulVecLin := by
          simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hcol
        simpa [hker] using this
      simpa using congrArg (fun v : Fin M → ℝ => v b) hvec
    have slotJac_rank {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (zhat : Lat K M) (j : Fin K) :
        let S := indexSet fhat zhat j
        let Ak : Matrix S (Fin M) ℝ := fun n m => jac fhat zhat (n : Fin N) (j, m)
        Ak.rank = M := by
      classical
      intro S Ak
      let A : Matrix S (Fin K × Fin M) ℝ :=
        (jac fhat zhat).submatrix (fun n : S => (n : Fin N)) id
      let P : Matrix (Fin M) (Fin K × Fin M) ℝ := fun m c =>
        if c.1 = j ∧ c.2 = m then (1 : ℝ) else 0
      have hfac : A = Ak * P := by
        ext n c
        rw [Matrix.mul_apply]
        dsimp [Ak, A, P]
        by_cases h1 : c.1 = j
        · have hsum :
              (∑ m : Fin M,
                  jac fhat zhat (↑n) (j, m) * (if c.1 = j ∧ c.2 = m then (1 : ℝ) else 0))
                = jac fhat zhat (↑n) (j, c.2) := by
            rw [Fintype.sum_eq_single c.2]
            · simp [h1]
            · intro m hm; simp [h1, show ¬ c.2 = m from fun h => hm h.symm]
          have hL : jac fhat zhat (↑n) c = jac fhat zhat (↑n) (j, c.2) := by
            rcases c with ⟨c1, c2⟩
            change jac fhat zhat (↑n) (c1, c2) = jac fhat zhat (↑n) (j, c2)
            simp only at h1; subst h1; rfl
          exact hL.trans hsum.symm
        · have hnI : (↑n : Fin N) ∈ S := n.property
          have hz := slotGrad_eq_zero_of_mem_index_ne fhat hfhatc zhat j c.1 h1 (↑n) hnI
          have hL : jac fhat zhat (↑n) c = 0 := by
            simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v c.2) hz
          rw [hL]
          exact Eq.symm (Finset.sum_eq_zero (fun m _ => by simp [h1]))
      have hrankA : A.rank = M := by
        simpa [subRank, A, S] using mechanism_rank hM (X:=X) fhat ghat hhat hfhatc zhat j
      have hle : A.rank ≤ Ak.rank := by simpa [hfac] using Matrix.rank_mul_le_left Ak P
      have hAk : Ak.rank ≤ M := by
        simpa [Fintype.card_fin] using Matrix.rank_le_card_width (A:=Ak)
      exact le_antisymm hAk (by simpa [hrankA] using hle)
    have at_most_one_slotBlock {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i : Fin K) (j j' : Fin K)
        (hj : slotBlock (H f ghat) z j i ≠ 0)
        (hj' : slotBlock (H f ghat) z j' i ≠ 0) :
        j = j' := by
      classical
      by_contra hne
      let zhat := H f ghat z
      obtain ⟨jMeet, hMeet, hMeetUniq⟩ :=
        unique_index_intersection_symm hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc z i
      obtain ⟨j0, hBne, hdis⟩ :
          ∃ j0 : Fin K, slotBlock (H f ghat) z j0 i ≠ 0 ∧
            indexSet fhat zhat j0 ∩ indexSet f z i = ∅ := by
        by_cases hjm : j = jMeet
        · have : j' ≠ jMeet := by intro h; exact hne (hjm.trans h.symm)
          refine ⟨j', hj', ?_⟩
          by_contra hne'
          have hneS : (indexSet fhat zhat j' ∩ indexSet f z i).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hne'
          exact this (hMeetUniq j' (by simpa [zhat] using hneS))
        · refine ⟨j, hj, ?_⟩
          by_contra hne'
          have hneS : (indexSet fhat zhat j ∩ indexSet f z i).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hne'
          exact hjm (hMeetUniq j (by simpa [zhat] using hneS))
      let S := indexSet fhat zhat j0
      let Ak : Matrix S (Fin M) ℝ := fun n m => jac fhat zhat (n : Fin N) (j0, m)
      let B := slotBlock (H f ghat) z j0 i
      have hmul : Ak * B = 0 := by
        ext n b
        have hL : jac f z (n : Fin N) (i, b) = 0 := by
          have hnI : (n : Fin N) ∉ indexSet f z i := by
            intro hn
            have : (n : Fin N) ∈ indexSet fhat zhat j0 ∩ indexSet f z i := ⟨n.property, hn⟩
            have : (n : Fin N) ∈ (∅ : Set (Fin N)) := by simpa [hdis] using this
            exact this.elim
          have : slotGrad f z (n : Fin N) i = 0 := by
            by_contra hne0; exact hnI (by simpa [indexSet] using hne0)
          simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v b) this
        have hR := jac_eq_slotJac_mul_slotBlock_apply (X:=X) f g hf ghat fhat hhat hfhatc
          z j0 i (n : Fin N) n.property b
        have : (∑ a : Fin M, Ak n a * B a b) = 0 := by
          simpa [Ak, B, hL, mul_comm, zhat] using hR.symm
        simpa [Matrix.mul_apply] using this
      have hrank : Ak.rank = M := by
        simpa [Ak, S, zhat] using slotJac_rank hM (X:=X) ghat fhat hhat hfhatc zhat j0
      have : B = 0 := eq_zero_of_left_mul_eq_zero_of_rank Ak B hrank hmul
      exact hBne this
    have exists_unique_slotBlock {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i : Fin K) :
        ∃! j : Fin K, slotBlock (H f ghat) z j i ≠ 0 := by
      classical
      obtain ⟨j0, hj0⟩ :=
        inferred_slot_depends_on_some_slot hM X f g hf hfc ghat fhat hhat z i
      have hj0' : slotBlock (H f ghat) z j0 i ≠ 0 := hj0
      refine ⟨j0, hj0', ?_⟩
      intro j1 hj1
      exact at_most_one_slotBlock hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc z i j1 j0
        hj1 hj0'
    have meet_nonempty_of_slotBlock_ne {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i j : Fin K)
        (hB : slotBlock (H f ghat) z j i ≠ 0) :
        (indexSet fhat (H f ghat z) j ∩ indexSet f z i).Nonempty := by
      classical
      by_contra hempty
      have hdis : indexSet fhat (H f ghat z) j ∩ indexSet f z i = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hempty
      let zhat := H f ghat z
      let S := indexSet fhat zhat j
      let Ak : Matrix S (Fin M) ℝ := fun n m => jac fhat zhat (n : Fin N) (j, m)
      let B := slotBlock (H f ghat) z j i
      have hmul : Ak * B = 0 := by
        ext n b
        have hL : jac f z (n : Fin N) (i, b) = 0 := by
          have hnI : (n : Fin N) ∉ indexSet f z i := by
            intro hn
            have hinter : (n : Fin N) ∈ indexSet fhat (H f ghat z) j ∩ indexSet f z i :=
              ⟨by simpa [zhat] using n.property, hn⟩
            rw [hdis] at hinter
            exact hinter.elim
          have hsg : slotGrad f z (n : Fin N) i = 0 := by
            by_contra hne0
            exact hnI (by simpa [indexSet] using hne0)
          simpa [slotGrad] using congrArg (fun v : Fin M → ℝ => v b) hsg
        have hR := jac_eq_slotJac_mul_slotBlock_apply (X:=X) f g hf ghat fhat hhat hfhatc
          z j i (n : Fin N) n.property b
        have : (∑ a : Fin M, Ak n a * B a b) = 0 := by
          simpa [Ak, B, hL, mul_comm, zhat] using hR.symm
        simpa [Matrix.mul_apply] using this
      have hrank : Ak.rank = M := by
        simpa [Ak, S, zhat] using slotJac_rank hM (X:=X) ghat fhat hhat hfhatc zhat j
      have : B = 0 := eq_zero_of_left_mul_eq_zero_of_rank Ak B hrank hmul
      exact hB this
    let slotPerm {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) : Fin K → Fin K :=
      fun i => Classical.choose (exists_unique_slotBlock hM (X:=X) f g hf hfc hfi
        ghat fhat hhat hfhatc z i).exists
    have slotPerm_spec {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i : Fin K) :
        slotBlock (H f ghat) z (slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z i) i ≠ 0 :=
      Classical.choose_spec (exists_unique_slotBlock hM (X:=X) f g hf hfc hfi
        ghat fhat hhat hfhatc z i).exists
    have slotPerm_eq {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i j : Fin K) (hj : slotBlock (H f ghat) z j i ≠ 0) :
        slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z i = j :=
      Eq.symm <| (exists_unique_slotBlock hM (X:=X) f g hf hfc hfi
        ghat fhat hhat hfhatc z i).unique hj
        (slotPerm_spec hM f g hf hfc hfi ghat fhat hhat hfhatc z i)
    have slotPerm_injective {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) :
        Function.Injective (slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z) := by
      intro i₁ i₂ heq
      let j := slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z i₁
      have hj1 := slotPerm_spec hM f g hf hfc hfi ghat fhat hhat hfhatc z i₁
      have hj2 : slotBlock (H f ghat) z j i₂ ≠ 0 := by
        simpa [j, heq] using slotPerm_spec hM f g hf hfc hfi ghat fhat hhat hfhatc z i₂
      have hm1 := meet_nonempty_of_slotBlock_ne hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
        z i₁ j hj1
      have hm2 := meet_nonempty_of_slotBlock_ne hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
        z i₂ j hj2
      exact (unique_index_intersection hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
        z j).unique hm1 hm2
    have continuous_slotBlock_entry {K M N : ℕ}
        {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (j i : Fin K) (a b : Fin M) :
        Continuous fun z : Lat K M => slotBlock (H f ghat) z j i a b := by
      have hcf := (contDiff_H (X:=X) f g hf ghat fhat hhat).continuous_fderiv_apply (by decide)
      change Continuous fun z => fderiv ℝ (H f ghat) z (Pi.single i (Pi.single b 1)) j a
      exact (continuous_apply a).comp <|
        (continuous_apply j).comp <|
          hcf.comp (Continuous.prodMk continuous_id continuous_const)
    have isOpen_slotBlock_ne {K M N : ℕ}
        {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (j i : Fin K) :
        IsOpen {z : Lat K M | slotBlock (H f ghat) z j i ≠ 0} := by
      have hcont : Continuous fun z : Lat K M => slotBlock (H f ghat) z j i :=
        continuous_matrix fun a b =>
          continuous_slotBlock_entry (X:=X) f g hf ghat fhat hhat j i a b
      exact isOpen_ne.preimage hcont
    have isClosed_slotBlock_ne {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (j i : Fin K) :
        IsClosed {z : Lat K M | slotBlock (H f ghat) z j i ≠ 0} := by
      have hcompl :
          {z : Lat K M | slotBlock (H f ghat) z j i ≠ 0}ᶜ
            = ⋃ j' : Fin K, ⋃ (_ : j' ≠ j), {z | slotBlock (H f ghat) z j' i ≠ 0} := by
        ext z; constructor
        · intro hz
          obtain ⟨j', hj', _⟩ := exists_unique_slotBlock hM (X:=X) f g hf hfc hfi
            ghat fhat hhat hfhatc z i
          have hne : j' ≠ j := fun h => hz (by simpa [h] using hj')
          exact Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hne, hj'⟩⟩
        · intro hz
          rcases Set.mem_iUnion.mp hz with ⟨j', hj'⟩
          rcases Set.mem_iUnion.mp hj' with ⟨hne, hjne⟩
          intro hmem
          exact hne ((exists_unique_slotBlock hM (X:=X) f g hf hfc hfi
            ghat fhat hhat hfhatc z i).unique hjne hmem)
      refine isOpen_compl_iff.mp ?_
      simpa [hcompl] using
        isOpen_iUnion fun j' => isOpen_iUnion fun _ =>
          isOpen_slotBlock_ne (X:=X) f g hf ghat fhat hhat j' i
    have slotPerm_constant {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z₁ z₂ : Lat K M) :
        slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z₁ =
          slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z₂ := by
      classical
      funext i
      let π₁ := slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z₁
      let U := {z : Lat K M | slotBlock (H f ghat) z (π₁ i) i ≠ 0}
      have hclopen : IsClopen U :=
        ⟨isClosed_slotBlock_ne hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc (π₁ i) i,
          isOpen_slotBlock_ne (X:=X) f g hf ghat fhat hhat (π₁ i) i⟩
      haveI : PreconnectedSpace (Lat K M) := inferInstance
      have hUuniv : U = Set.univ :=
        IsClopen.eq_univ hclopen ⟨z₁, slotPerm_spec hM f g hf hfc hfi ghat fhat hhat hfhatc z₁ i⟩
      have hz2 : slotBlock (H f ghat) z₂ (π₁ i) i ≠ 0 := by
        have : z₂ ∈ U := by simpa [hUuniv]
        exact this
      exact (slotPerm_eq hM f g hf hfc hfi ghat fhat hhat hfhatc z₂ i (π₁ i) hz2).symm
    let globalPerm {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat) : Fin K → Fin K :=
      slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc (0 : Lat K M)
    have slotBlock_eq_zero_of_ne_global {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (i j : Fin K)
        (hne : j ≠ globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc i) :
        slotBlock (H f ghat) z j i = 0 := by
      have hEq := slotPerm_constant hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc 0 z
      have hne' : j ≠ slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc z i := by
        simpa [globalPerm, hEq] using hne
      by_contra hne0
      exact hne' (slotPerm_eq hM f g hf hfc hfi ghat fhat hhat hfhatc z i j hne0).symm
    have lat_eq_sum_single {K M : ℕ} (w : Lat K M) :
        w = ∑ k : Fin K, ∑ m : Fin M, w k m • (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M) := by
      classical
      ext k' m'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsingle : ∀ (k : Fin K) (m : Fin M),
          (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M) k' m' =
            if k = k' then (if m = m' then (1 : ℝ) else 0) else 0 := by
        intro k m
        by_cases hk : k = k'
        · subst hk
          rw [Pi.single_eq_same]
          by_cases hm : m = m'
          · subst hm; rw [Pi.single_eq_same]; simp
          · rw [Pi.single_eq_of_ne (Ne.symm hm)]; simp [hm]
        · rw [Pi.single_eq_of_ne (Ne.symm hk)]; simp [hk]
      simp_rw [hsingle]
      rw [Finset.sum_eq_single (a:=k')]
      · rw [Finset.sum_eq_single (a:=m')]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun m _ => by simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hasDerivAt_line {K M : ℕ} (z v : Lat K M) (t : ℝ) :
        HasDerivAt (fun s : ℝ => z + s • v) v t := by
      simpa using ((hasDerivAt_id (𝕜:=ℝ) t).smul_const v).const_add z
    have hasDerivAt_H_line {K M : ℕ}
        (Hmap : Lat K M → Lat K M) (hH : Differentiable ℝ Hmap)
        (z v : Lat K M) (t : ℝ) :
        HasDerivAt (fun s : ℝ => Hmap (z + s • v)) (fderiv ℝ Hmap (z + t • v) v) t := by
      have hlineF : HasFDerivAt (fun s : ℝ => z + s • v)
          ((1 : ℝ →L[ℝ] ℝ).smulRight v) t :=
        (hasDerivAt_iff_hasFDerivAt).1 (hasDerivAt_line z v t)
      have hcomp := ((hH (z + t • v)).hasFDerivAt).comp t hlineF
      have hD := HasFDerivAt.hasDerivAt hcomp
      have hEq : ((fderiv ℝ Hmap (z + t • v)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 =
          fderiv ℝ Hmap (z + t • v) v := by
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      exact hEq ▸ hD
    have hasDerivAt_H_line_slot {K M : ℕ}
        (Hmap : Lat K M → Lat K M) (hH : Differentiable ℝ Hmap)
        (z v : Lat K M) (j : Fin K) (t : ℝ) :
        HasDerivAt (fun s : ℝ => Hmap (z + s • v) j)
          (fderiv ℝ Hmap (z + t • v) v j) t := by
      let p : Lat K M →L[ℝ] (Fin M → ℝ) :=
        ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => (Fin M → ℝ)) j
      have hHline := hasDerivAt_H_line Hmap hH z v t
      have hproj : HasFDerivAt (⇑p) p (Hmap (z + t • v)) :=
        ContinuousLinearMap.hasFDerivAt p
      exact HasFDerivAt.comp_hasDerivAt (x:=t) hproj hHline
    have fderiv_v_slot_of_cross_zero {K M : ℕ}
        (Hmap : Lat K M → Lat K M) (y : Lat K M) (j i : Fin K) (v : Lat K M)
        (hv_i : v i = 0)
        (hpartial : ∀ i' : Fin K, i' ≠ i → slotBlock Hmap y j i' = 0) :
        fderiv ℝ Hmap y v j = 0 := by
      classical
      have hv := lat_eq_sum_single v
      have hmap : fderiv ℝ Hmap y v =
          ∑ k : Fin K, ∑ m : Fin M,
            v k m • fderiv ℝ Hmap y (Pi.single k (Pi.single m (1 : ℝ))) := by
        calc
          fderiv ℝ Hmap y v
              = fderiv ℝ Hmap y
                  (∑ k : Fin K, ∑ m : Fin M,
                    v k m • (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M)) := by
                conv_lhs => rw [hv]
          _ = ∑ k : Fin K, fderiv ℝ Hmap y
                  (∑ m : Fin M, v k m • (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M)) := by
                rw [map_sum]
          _ = ∑ k : Fin K, ∑ m : Fin M,
                  fderiv ℝ Hmap y (v k m • (Pi.single k (Pi.single m (1 : ℝ)) : Lat K M)) := by
                refine Fintype.sum_congr _ _ fun k => by rw [map_sum]
          _ = ∑ k : Fin K, ∑ m : Fin M,
                  v k m • fderiv ℝ Hmap y (Pi.single k (Pi.single m (1 : ℝ))) := by
                refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun m =>
                  ContinuousLinearMap.map_smul (fderiv ℝ Hmap y) _ _
      apply funext; intro a
      have hx : (fderiv ℝ Hmap y v j) a =
          ∑ k : Fin K, ∑ m : Fin M,
            v k m * fderiv ℝ Hmap y (Pi.single k (Pi.single m 1)) j a := by
        have := congrArg (fun w : Lat K M => w j a) hmap
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      rw [hx]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hk : k = i
      · have : v k m = 0 := by
          rw [hk]
          simpa using congrArg (fun w : Fin M → ℝ => w m) hv_i
        simp [this]
      · have hB := hpartial k hk
        have : fderiv ℝ Hmap y (Pi.single k (Pi.single m 1)) j a = 0 := by
          have := congrArg (fun M : Matrix (Fin M) (Fin M) ℝ => M a m) hB
          simpa [slotBlock] using this
        simp [this]
    have eq_of_cross_blocks_zero {K M : ℕ}
        (Hmap : Lat K M → Lat K M) (hH : Differentiable ℝ Hmap)
        (j i : Fin K)
        (hpartial : ∀ (y : Lat K M) (i' : Fin K), i' ≠ i → slotBlock Hmap y j i' = 0)
        (z z' : Lat K M) (heq : z i = z' i) :
        Hmap z j = Hmap z' j := by
      classical
      let v : Lat K M := z' - z
      have hv_i : v i = 0 := by
        ext m; simp [v, heq]
      let ψ : ℝ → Fin M → ℝ := fun s => Hmap (z + s • v) j
      have hdiff : Differentiable ℝ ψ := fun t =>
        (hasDerivAt_H_line_slot Hmap hH z v j t).differentiableAt
      have hderiv0 : ∀ t, deriv ψ t = 0 := by
        intro t
        have hD := hasDerivAt_H_line_slot Hmap hH z v j t
        have hval : fderiv ℝ Hmap (z + t • v) v j = 0 :=
          fderiv_v_slot_of_cross_zero Hmap (z + t • v) j i v hv_i
            (fun i' hi => hpartial _ i' hi)
        rw [hD.deriv, hval]
      have hconst := is_const_of_deriv_eq_zero hdiff hderiv0
      have hz : ψ 0 = Hmap z j := by simp [ψ]
      have hz' : ψ 1 = Hmap z' j := by
        change Hmap (z + (1 : ℝ) • (z' - z)) j = Hmap z' j
        simp
      exact hz.symm.trans ((hconst 0 1).trans hz')
    let embedSlot {K M : ℕ} (k : Fin K) (v : Fin M → ℝ) : Lat K M :=
      fun i => if i = k then v else 0
    have contDiff_embedSlot {K M : ℕ} (k : Fin K) : ContDiff ℝ 1 (embedSlot (K:=K) (M:=M) k) := by
      refine contDiff_pi.2 fun i => ?_
      by_cases h : i = k
      · convert (contDiff_id : ContDiff ℝ 1 (id : (Fin M → ℝ) → Fin M → ℝ))
        funext v; simp [embedSlot, h]
      · convert (contDiff_const : ContDiff ℝ 1 (fun _ : Fin M → ℝ => (0 : Fin M → ℝ)))
        funext v; simp [embedSlot, h]
    let slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) : (Fin M → ℝ) → (Fin M → ℝ) :=
      fun v => H f ghat (embedSlot k v) (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k)
    have contDiff_slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        ContDiff ℝ 1 (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      let j := globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k
      have h1 : ContDiff ℝ 1 (H f ghat ∘ embedSlot k) :=
        (contDiff_H (X:=X) f g hf ghat fhat hhat).comp (contDiff_embedSlot k)
      exact (contDiff_apply (ι := Fin K) (E := Fin M → ℝ) (𝕜 := ℝ) j).comp h1
    let freezeSlot {K M : ℕ} (k : Fin K) (vk : Fin M → ℝ) (w : Lat K M) : Lat K M :=
      fun i => if i = k then vk else w i
    have contDiff_freezeSlot {K M : ℕ} (k : Fin K) (vk : Fin M → ℝ) :
        ContDiff ℝ 1 (freezeSlot (K:=K) (M:=M) k vk) := by
      refine contDiff_pi.2 fun i => ?_
      by_cases h : i = k
      · subst h; simpa [freezeSlot] using contDiff_const
      · simpa [freezeSlot, h] using contDiff_apply (ι := Fin K) (E := Fin M → ℝ) (𝕜 := ℝ) i
    have H_eq_slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (z : Lat K M) (k : Fin K) :
        H f ghat z (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k) =
          slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k (z k) := by
      classical
      let j := globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k
      let z0 : Lat K M := embedSlot k (z k)
      have hpartial : ∀ (y : Lat K M) (i' : Fin K), i' ≠ k →
          slotBlock (H f ghat) y j i' = 0 := by
        intro y i' hi'
        have hne : j ≠ globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc i' := by
          intro hji
          have hinj := slotPerm_injective hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc 0
          have hπk : slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc 0 k = j := by
            simp [j, globalPerm]
          have hπi' : slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc 0 i' = j := hji.symm
          exact hi' (hinj (hπk.trans hπi'.symm)).symm
        exact slotBlock_eq_zero_of_ne_global hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
          y i' j hne
      have hHdiff := differentiable_H (X:=X) f g hf ghat fhat hhat
      have heq_slot : z k = z0 k := by simp [z0, embedSlot]
      have hEq := eq_of_cross_blocks_zero (H f ghat) hHdiff j k hpartial z z0 heq_slot
      simpa [j, z0, slotMap] using hEq
    let baseLat {K M : ℕ} : Lat K M := 0
    let invSection {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) (w : Fin M → ℝ) : Lat K M :=
      Function.update (H f ghat baseLat)
        (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k) w
    have contDiff_invSection {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        ContDiff ℝ 1 (invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      change ContDiff ℝ 1
        (Function.update (H f ghat baseLat)
          (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k))
      exact contDiff_update (𝕜:=ℝ) (1 : WithTop ℕ∞) (H f ghat baseLat)
        (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k)
    let slotMapInv {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) : (Fin M → ℝ) → (Fin M → ℝ) :=
      fun w => Ginv g fhat (invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k w) k
    have contDiff_slotMapInv {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        ContDiff ℝ 1 (slotMapInv hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      have h1 : ContDiff ℝ 1
          (Ginv g fhat ∘ invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k) :=
        (contDiff_Ginv (X:=X) f g hf ghat fhat hhat).comp
          (contDiff_invSection hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k)
      exact (contDiff_apply (ι := Fin K) (E := Fin M → ℝ) (𝕜 := ℝ) k).comp h1
    have H_embed_other_eq_base {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) (v : Fin M → ℝ) (k' : Fin K) (hk : k' ≠ k) :
        H f ghat (embedSlot k v)
            (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k') =
          H f ghat baseLat
            (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k') := by
      have h1 := H_eq_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
        (embedSlot k v) k'
      have h0 := H_eq_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc baseLat k'
      have hv : (embedSlot k v) k' = (0 : Fin M → ℝ) := by simp [embedSlot, hk]
      have hbase : baseLat k' = (0 : Fin M → ℝ) := by simp [baseLat]
      calc
        H f ghat (embedSlot k v) (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k')
            = slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k' ((embedSlot k v) k') := h1
        _ = slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k' 0 := by simp [hv]
        _ = slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k' (baseLat k') := by simp [hbase]
        _ = H f ghat baseLat (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k') := h0.symm
    have invSection_eq_H_embed {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) (v : Fin M → ℝ) :
        invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k
            (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k v) =
          H f ghat (embedSlot k v) := by
      classical
      let j := globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k
      apply funext; intro jout
      by_cases hj : jout = j
      · subst hj
        simp [invSection, Function.update_self, j, slotMap]
      · have hjne : jout ≠ j := hj
        have hinj := slotPerm_injective hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc 0
        have hsurj : Function.Surjective
            (slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc 0) :=
          (Finite.injective_iff_surjective (f :=
            slotPerm hM f g hf hfc hfi ghat fhat hhat hfhatc 0)).1 hinj
        obtain ⟨k', hk'⟩ := (by simpa [globalPerm] using hsurj jout :
          ∃ k' : Fin K, globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k' = jout)
        have hk'ne : k' ≠ k := by
          intro hkk
          exact hjne (by simpa [j, hkk] using hk'.symm)
        have hupd :
            Function.update (H f ghat baseLat) j
              (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k v) jout =
              H f ghat baseLat jout :=
          Function.update_of_ne hjne _ _
        calc
          invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k
              (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k v) jout
              = H f ghat baseLat jout := by simpa [invSection] using hupd
          _ = H f ghat baseLat
                (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k') := by simp [hk']
          _ = H f ghat (embedSlot k v)
                (globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k') :=
              (H_embed_other_eq_base hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc
                k v k' hk'ne).symm
          _ = H f ghat (embedSlot k v) jout := by simp [hk']
    have leftInverse_slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        Function.LeftInverse
          (slotMapInv hM f g hf hfc hfi ghat fhat hhat hfhatc k)
          (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      intro v
      have hsec := invSection_eq_H_embed hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k v
      have hL := leftInverse_Ginv_H (X:=X) f g hf ghat fhat hhat (embedSlot k v)
      calc
        slotMapInv hM f g hf hfc hfi ghat fhat hhat hfhatc k
            (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k v)
            = Ginv g fhat (H f ghat (embedSlot k v)) k := by
              simp [slotMapInv, hsec]
        _ = embedSlot k v k := by simpa using congrArg (fun z : Lat K M => z k) hL
        _ = v := by simp [embedSlot]
    have rightInverse_slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        Function.RightInverse
          (slotMapInv hM f g hf hfc hfi ghat fhat hhat hfhatc k)
          (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      intro w
      let j := globalPerm hM f g hf hfc hfi ghat fhat hhat hfhatc k
      let zhat := invSection hM f g hf hfc hfi ghat fhat hhat hfhatc k w
      let u := Ginv g fhat zhat k
      have hR := rightInverse_Ginv_H (X:=X) f g hf ghat fhat hhat zhat
      have hzj : zhat j = w := by
        simp [zhat, invSection, j, Function.update_self]
      have h1 : H f ghat (Ginv g fhat zhat) j = w := by
        simp [hR, hzj]
      have h2 : H f ghat (Ginv g fhat zhat) j =
          slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k u := by
        simpa [j] using
          H_eq_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc (Ginv g fhat zhat) k
      simpa [slotMapInv, zhat, u] using (h2.symm.trans h1)
    have isSlotDiffeo_slotMap {K M N : ℕ}
        (hM : 0 < M) {X : Set (Obs N)}
        (f : Lat K M → Obs N) (g : Obs N → Lat K M) (hf : IsDiffeoWithInv f g X)
        (hfc : IsCompositional f) (hfi : IsIrreducible f)
        (ghat : Obs N → Lat K M) (fhat : Lat K M → Obs N) (hhat : IsDiffeoWithInv fhat ghat X)
        (hfhatc : IsCompositional fhat)
        (k : Fin K) :
        IsSlotDiffeo (slotMap hM f g hf hfc hfi ghat fhat hhat hfhatc k) := by
      refine ⟨contDiff_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k, ?_⟩
      refine ⟨slotMapInv hM f g hf hfc hfi ghat fhat hhat hfhatc k,
        contDiff_slotMapInv hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k, ?_, ?_⟩
      · exact leftInverse_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k
      · exact rightInverse_slotMap hM (X:=X) f g hf hfc hfi ghat fhat hhat hfhatc k
    let π := globalPerm hM f g hf hfc hfi ghat fhat hhat hhatc
    let F := slotMap hM f g hf hfc hfi ghat fhat hhat hhatc
    have factor : ∀ z k, H f ghat z (π k) = F k (z k) :=
      H_eq_slotMap hM f g hf hfc hfi ghat fhat hhat hhatc
    have hπ : Function.Injective π :=
      slotPerm_injective hM f g hf hfc hfi ghat fhat hhat hhatc 0
    intro k
    have hFk := isSlotDiffeo_slotMap hM f g hf hfc hfi ghat fhat hhat hhatc k
    refine ⟨π k, ⟨F k, hFk, fun z => factor z k⟩, ?_⟩
    rintro j ⟨h, ⟨_, r, _, hr, _⟩, hdep⟩
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hπ j
    by_contra hne
    have hik : i ≠ k := fun e => hne (congrArg π e)
    let w : Lat K M := Pi.single k 1
    have hz (z : Lat K M) : h (z k) = F i (z i) := (hdep z).symm.trans (factor z i)
    have hw : h 1 = F i 0 := by simpa [w, Pi.single_eq_of_ne hik] using hz w
    have h0 : h 0 = F i 0 := hz 0
    have he := hr.injective (hw.trans h0.symm)
    exact one_ne_zero (congrFun he (⟨0,hM⟩ : Fin M))

end ObjectCentric
