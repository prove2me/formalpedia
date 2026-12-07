-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.indep_past_increment
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:30:08.447582+00:00
-- url     : https://prove2.me/submissions/8f97e488-d322-4b5b-9f84-76e89555e9b2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω₀ → ℝ}
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) :
    ∀ (x : ℝ) (s t : ℝ≥0),
      Indep
        (MeasurableSpace.comap
          (fun p : Ω₀ × ℝ => fun r : {r : ℝ≥0 // r ≤ s} => p.2 + Y r.1 p.1)
          inferInstance)
        (MeasurableSpace.comap
          (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1))
          inferInstance)
        (P.map fun ω => (ω, x)) := by
  intro x s t
  classical
  have hXincr_meas : ∀ a b : ℝ≥0, Measurable (ProbabilityTheory.increment X a b) :=
    fun a b => (hXmeas b).sub (hXmeas a)
  have hYincr_meas : ∀ a b : ℝ≥0, Measurable (ProbabilityTheory.increment Y a b) :=
    fun a b => (hYmeas b).sub (hYmeas a)
  have hΦmeas : ∀ y : ℝ, Measurable (fun ω : Ω₀ => (ω, y)) :=
    fun y => measurable_id.prodMk measurable_const
  -- Monotonicity of `Indep` in both σ-algebras.
  have indep_mono : ∀ {m₁ m₁' m₂ m₂' : MeasurableSpace Ω₀},
      m₁' ≤ m₁ → m₂' ≤ m₂ → Indep m₁ m₂ P → Indep m₁' m₂' P := by
    intro m₁ m₁' m₂ m₂' h₁ h₂ h
    rw [Indep_iff] at h ⊢
    intro A B hA hB
    exact h A B (h₁ A hA) (h₂ B hB)
  -- Splitting an index in `Fin (m + n)` into its two parts.
  have fin_split : ∀ {m n : ℕ} (k : Fin (m + n)),
      (∃ i : Fin m, k = Fin.castAdd n i) ∨ (∃ i : Fin n, k = Fin.natAdd m i) := by
    intro m n k
    by_cases h : k.val < m
    · exact Or.inl ⟨⟨k.val, h⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨k.val - m, by omega⟩, Fin.ext ?_⟩
      show k.val = m + (k.val - m)
      omega
  -- Monotonicity of an appended tuple.
  have monotone_append : ∀ {m n : ℕ} {f : Fin m → ℝ≥0} {g : Fin n → ℝ≥0},
      Monotone f → Monotone g → (∀ i j, f i ≤ g j) → Monotone (Fin.append f g) := by
    intro m n f g hf hg h i j hij
    rcases fin_split i with ⟨i', rfl⟩ | ⟨i', rfl⟩ <;>
      rcases fin_split j with ⟨j', rfl⟩ | ⟨j', rfl⟩
    · rw [Fin.append_left, Fin.append_left]
      exact hf hij
    · rw [Fin.append_left, Fin.append_right]
      exact h i' j'
    · exfalso
      have h1 : m + i'.val ≤ j'.val := hij
      have h2 := j'.2
      omega
    · rw [Fin.append_right, Fin.append_right]
      exact hg (by show i'.val ≤ j'.val; have h1 : m + i'.val ≤ m + j'.val := hij; omega)
  -- STEP 1: finite past of `X` is independent of the future increment.
  have hXfin : ∀ (G : Finset {r : ℝ≥0 // r ≤ s}),
      Indep (⨆ r ∈ G, MeasurableSpace.comap (X r.1) inferInstance)
        (MeasurableSpace.comap (ProbabilityTheory.increment X s (s + t)) inferInstance) P := by
    intro G
    set F' : Finset {r : ℝ≥0 // r ≤ s} := insert ⟨s, le_refl s⟩ G with hF'def
    set n' := F'.card with hn'def
    have hn'pos : 0 < n' := Finset.card_pos.mpr ⟨⟨s, le_refl s⟩, Finset.mem_insert_self _ _⟩
    set e : Fin n' ↪o {r : ℝ≥0 // r ≤ s} := F'.orderEmbOfFin rfl with hedef
    have he_le : ∀ i : Fin n', (e i : ℝ≥0) ≤ s := by
      intro i
      have hmem : (e i : {r : ℝ≥0 // r ≤ s}) ∈ F' := F'.orderEmbOfFin_mem rfl i
      rw [hF'def] at hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]
      · exact (e i).2
    have hg_mono : Monotone (fun i : Fin n' => (e i : ℝ≥0)) := fun i j hij => e.monotone hij
    set g : Fin n' → ℝ≥0 := fun i => (e i : ℝ≥0) with hgdef
    set a : Fin (n' + 1) → ℝ≥0 := Fin.cons (0 : ℝ≥0) g with hadef
    set b : Fin 2 → ℝ≥0 := Fin.append (m := 1) (n := 1) (fun _ : Fin 1 => s)
      (fun _ : Fin 1 => s + t) with hbdef
    set q : Fin (n' + 3) → ℝ≥0 := Fin.append (m := n' + 1) (n := 2) a b with hqdef
    have ha_mono : Monotone a := by
      rw [hadef, Fin.monotone_iff_le_succ]
      intro i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn'pos⟩ := Fin.ext hi
        subst hi0
        have hcast0 : Fin.castSucc (⟨0, hn'pos⟩ : Fin n') = (0 : Fin (n' + 1)) :=
          Fin.ext (by simp)
        rw [hcast0, Fin.cons_zero, Fin.cons_succ]
        exact zero_le
      · have hcast : Fin.castSucc i = Fin.succ ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by show i.val = i.val - 1 + 1; omega)
        rw [hcast, Fin.cons_succ, Fin.cons_succ]
        exact hg_mono (by show i.val - 1 ≤ i.val; omega)
    have ha_le : ∀ i : Fin (n' + 1), a i ≤ s := by
      intro i
      rw [hadef]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [Fin.cons_zero]
        exact zero_le
      · rw [Fin.cons_succ]
        exact he_le i'
    have hb_mono : Monotone b := by
      rw [hbdef]
      exact monotone_append monotone_const monotone_const
        (fun i j => le_add_of_nonneg_right zero_le)
    have hb_ge : ∀ j : Fin 2, s ≤ b j := by
      intro j
      rw [hbdef]
      rcases fin_split (m := 1) (n := 1) j with ⟨j', rfl⟩ | ⟨j', rfl⟩
      · rw [Fin.append_left]
      · rw [Fin.append_right]
        exact le_add_of_nonneg_right zero_le
    have hq_mono : Monotone q := by
      rw [hqdef]
      exact monotone_append ha_mono hb_mono (fun i j => le_trans (ha_le i) (hb_ge j))
    have hq0 : q ⟨0, by omega⟩ = 0 := by
      have e0 : (⟨0, by omega⟩ : Fin (n' + 3)) = Fin.castAdd 2 (⟨0, by omega⟩ : Fin (n' + 1)) :=
        Fin.ext rfl
      rw [hqdef, e0, Fin.append_left, hadef]
      have e0' : (⟨0, by omega⟩ : Fin (n' + 1)) = 0 := Fin.ext (by simp)
      rw [e0', Fin.cons_zero]
    have hq_e : ∀ i : Fin n', q ⟨i.val + 1, by omega⟩ = (e i : ℝ≥0) := by
      intro i
      have e1 : (⟨i.val + 1, by omega⟩ : Fin (n' + 3))
          = Fin.castAdd 2 (⟨i.val + 1, by omega⟩ : Fin (n' + 1)) := Fin.ext rfl
      rw [hqdef, e1, Fin.append_left, hadef]
      have e2 : (⟨i.val + 1, by omega⟩ : Fin (n' + 1)) = Fin.succ i := Fin.ext rfl
      rw [e2, Fin.cons_succ]
    have hq_s : q ⟨n' + 1, by omega⟩ = s := by
      have e1 : (⟨n' + 1, by omega⟩ : Fin (n' + 3)) = Fin.natAdd (n' + 1) (0 : Fin 2) :=
        Fin.ext (by show n' + 1 = n' + 1 + 0; omega)
      rw [hqdef, e1, Fin.append_right, hbdef]
      have e2 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext rfl
      rw [e2, Fin.append_left]
    have hq_st : q ⟨n' + 2, by omega⟩ = s + t := by
      have e1 : (⟨n' + 2, by omega⟩ : Fin (n' + 3)) = Fin.natAdd (n' + 1) (1 : Fin 2) :=
        Fin.ext (by show n' + 2 = n' + 1 + 1; omega)
      rw [hqdef, e1, Fin.append_right, hbdef]
      have e2 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) :=
        Fin.ext (by show (1 : ℕ) = 1 + 0; omega)
      rw [e2, Fin.append_right]
    set k₀ : Fin (n' + 2) := ⟨n' + 1, by omega⟩ with hk₀def
    set S : Set (Fin (n' + 2)) := {k | k ≠ k₀} with hSdef
    have hii := (hX.indep_increments (n' + 2) q hq_mono).iIndep
    have hle : ∀ k : Fin (n' + 2), ∀ s : Set Ω₀,
        MeasurableSet[MeasurableSpace.comap
          (ProbabilityTheory.increment X (q k.castSucc) (q k.succ)) inferInstance] s →
        MeasurableSet s :=
      fun k => (hXincr_meas _ _).comap_le
    have hdisj : Disjoint S {k₀} := by
      rw [Set.disjoint_singleton_right, hSdef]
      simp
    have hk0 : ProbabilityTheory.increment X (q (Fin.castSucc k₀)) (q (Fin.succ k₀))
        = ProbabilityTheory.increment X s (s + t) := by
      have e1 : Fin.castSucc k₀ = (⟨n' + 1, by omega⟩ : Fin (n' + 3)) := rfl
      have e2 : Fin.succ k₀ = (⟨n' + 2, by omega⟩ : Fin (n' + 3)) := rfl
      rw [e1, e2, hq_s, hq_st]
    have hIndep2 : Indep
        (⨆ k ∈ S, MeasurableSpace.comap
          (ProbabilityTheory.increment X (q k.castSucc) (q k.succ)) inferInstance)
        (MeasurableSpace.comap (ProbabilityTheory.increment X s (s + t)) inferInstance) P := by
      have h := indep_iSup_of_disjoint hle hii hdisj
      rw [iSup_singleton, hk0] at h
      exact h
    -- Each coordinate `X r`, `r ∈ G`, is a finite sum of partition increments.
    have hcoord : ∀ r ∈ G,
        MeasurableSpace.comap (X r.1) inferInstance ≤
          ⨆ k ∈ S, MeasurableSpace.comap
            (ProbabilityTheory.increment X (q k.castSucc) (q k.succ)) inferInstance := by
      intro r hr
      have hrF' : (r : {r : ℝ≥0 // r ≤ s}) ∈ F' := Finset.mem_insert_of_mem hr
      obtain ⟨i, hi⟩ := (F'.orderIsoOfFin rfl).surjective ⟨r, hrF'⟩
      have hei : (e i : ℝ≥0) = r.1 := by
        have h1 : e i = (r : {r : ℝ≥0 // r ≤ s}) := by
          rw [hedef, ← Finset.coe_orderIsoOfFin_apply, hi]
        exact congrArg Subtype.val h1
      set f : ℕ → (Ω₀ → ℝ) := fun j => if h : j < n' + 3 then X (q ⟨j, h⟩) else 0 with hfdef
      have hf : ∀ j : ℕ, ∀ hj : j < n' + 3, f j = X (q ⟨j, hj⟩) := by
        intro j hj
        rw [hfdef]
        simp only [dif_pos hj]
      have hf0 : f 0 = 0 := by
        have h0 : f 0 = X (q ⟨0, by omega⟩) := hf 0 (by omega)
        rw [h0, hq0]
        exact hX.start_zero
      have htele : ∀ m : ℕ, ∀ hm : m ≤ n' + 1,
          ∑ j ∈ Finset.range m, (f (j + 1) - f j) = f m - f 0 := by
        intro m
        induction m with
        | zero => intro hm; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega)]
          abel
      have hXr : X r.1 = ∑ j ∈ Finset.range (i.val + 1), (f (j + 1) - f j) := by
        have h1 : X r.1 = f (i.val + 1) := by
          rw [hf (i.val + 1) (by omega)]
          rw [hq_e i, hei]
        rw [h1, htele (i.val + 1) (by omega), hf0, sub_zero]
      rw [← measurable_iff_comap_le, hXr, Finset.sum_fn]
      apply Finset.measurable_sum
      intro j hj
      have hj1 : j < i.val + 1 := Finset.mem_range.mp hj
      have hi2 := i.2
      have hj2 : j + 1 < n' + 3 := by omega
      have hj3 : j < n' + 3 := by omega
      rw [hf (j + 1) hj2, hf j hj3]
      have hmemS : (⟨j, by omega⟩ : Fin (n' + 2)) ∈ S := by
        rw [hSdef]
        simp only [Set.mem_setOf_eq]
        intro hcon
        have hval : j = n' + 1 := congrArg Fin.val hcon
        omega
      have hle_j : MeasurableSpace.comap
            (ProbabilityTheory.increment X
              (q (Fin.castSucc (⟨j, by omega⟩ : Fin (n' + 2))))
              (q (Fin.succ (⟨j, by omega⟩ : Fin (n' + 2))))) inferInstance ≤
          ⨆ k ∈ S, MeasurableSpace.comap
            (ProbabilityTheory.increment X (q k.castSucc) (q k.succ)) inferInstance :=
        le_trans
          (le_iSup (fun _ : (⟨j, by omega⟩ : Fin (n' + 2)) ∈ S =>
            MeasurableSpace.comap
              (ProbabilityTheory.increment X
                (q (Fin.castSucc (⟨j, by omega⟩ : Fin (n' + 2))))
                (q (Fin.succ (⟨j, by omega⟩ : Fin (n' + 2))))) inferInstance) hmemS)
          (le_iSup (fun k => ⨆ _ : k ∈ S, MeasurableSpace.comap
            (ProbabilityTheory.increment X (q k.castSucc) (q k.succ)) inferInstance)
            (⟨j, by omega⟩ : Fin (n' + 2)))
      exact Measurable.of_comap_le hle_j
    exact indep_mono
      (iSup_le fun r => iSup_le fun hr => hcoord r hr) le_rfl hIndep2
  -- STEP 2: finite past of `Y` is independent of the future increment (π-systems
  -- + null perturbation from the `X` version).
  have hYfin : ∀ (G : Finset {r : ℝ≥0 // r ≤ s}),
      Indep (⨆ r ∈ G, MeasurableSpace.comap (Y r.1) inferInstance)
        (MeasurableSpace.comap (ProbabilityTheory.increment Y s (s + t)) inferInstance) P := by
    intro G
    set p1 : Set (Set Ω₀) := {S | ∃ (H : Finset {r : ℝ≥0 // r ≤ s})
      (A : {r : ℝ≥0 // r ≤ s} → Set ℝ),
      H ⊆ G ∧ (∀ r, MeasurableSet (A r)) ∧ S = ⋂ r ∈ H, (Y r.1) ⁻¹' A r} with hp1def
    set p2 : Set (Set Ω₀) := {S | ∃ B : Set ℝ, MeasurableSet B ∧
      (ProbabilityTheory.increment Y s (s + t)) ⁻¹' B = S} with hp2def
    have hp1 : IsPiSystem p1 := by
      intro S hS T hT _
      rw [hp1def, Set.mem_setOf_eq] at hS hT
      obtain ⟨H₁, A₁, hH₁, hA₁, rfl⟩ := hS
      obtain ⟨H₂, A₂, hH₂, hA₂, rfl⟩ := hT
      refine ⟨H₁ ∪ H₂,
        fun r => if r ∈ H₁ then (if r ∈ H₂ then A₁ r ∩ A₂ r else A₁ r) else A₂ r,
        Finset.union_subset hH₁ hH₂, fun r => ?_, ?_⟩
      · by_cases h1 : r ∈ H₁ <;> by_cases h2 : r ∈ H₂ <;>
          simp only [h1, h2, if_true, if_false] <;>
          first | exact (hA₁ r).inter (hA₂ r) | exact hA₁ r | exact hA₂ r
      · ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩ r hr
          rcases hr with hr1 | hr2
          · by_cases h2r : r ∈ H₂
            · simp only [hr1, h2r, if_true]
              exact ⟨h1 r hr1, h2 r h2r⟩
            · simp only [hr1, h2r, if_true, if_false]
              exact h1 r hr1
          · by_cases h1r : r ∈ H₁
            · simp only [h1r, hr2, if_true]
              exact ⟨h1 r h1r, h2 r hr2⟩
            · simp only [h1r, hr2, if_false]
              exact h2 r hr2
        · intro h
          constructor
          · intro r hr1
            have hω := h r (Or.inl hr1)
            by_cases h2r : r ∈ H₂
            · simp only [hr1, h2r, if_true] at hω
              exact hω.1
            · simp only [hr1, h2r, if_true, if_false] at hω
              exact hω
          · intro r hr2
            have hω := h r (Or.inr hr2)
            by_cases h1r : r ∈ H₁
            · simp only [h1r, hr2, if_true] at hω
              exact hω.2
            · simp only [h1r, hr2, if_false] at hω
              exact hω
    have hp2 : IsPiSystem p2 := by
      intro S hS T hT _
      rw [hp2def, Set.mem_setOf_eq] at hS hT
      obtain ⟨B₁, hB₁, rfl⟩ := hS
      obtain ⟨B₂, hB₂, rfl⟩ := hT
      exact ⟨B₁ ∩ B₂, hB₁.inter hB₂, Set.preimage_inter⟩
    have hIndepSets : IndepSets p1 p2 P := by
      rw [IndepSets_iff]
      intro S T hS hT
      rw [hp1def, Set.mem_setOf_eq] at hS
      rw [hp2def, Set.mem_setOf_eq] at hT
      obtain ⟨H, A, hHG, hAmeas, rfl⟩ := hS
      obtain ⟨B, hBmeas, rfl⟩ := hT
      set S' : Set Ω₀ := ⋂ r ∈ H, (X r.1) ⁻¹' A r with hS'def
      set T' : Set Ω₀ := (ProbabilityTheory.increment X s (s + t)) ⁻¹' B with hT'def
      have haeH : ∀ᵐ ω ∂P, ∀ r ∈ H, Y r.1 ω = X r.1 ω := by
        rw [eventually_all_finset H]
        intro r hr
        exact hYae r.1
      have hST : P ((⋂ r ∈ H, (Y r.1) ⁻¹' A r) ∩
          (ProbabilityTheory.increment Y s (s + t)) ⁻¹' B) = P (S' ∩ T') := by
        apply measure_congr
        filter_upwards [haeH, hYae (s + t), hYae s] with ω hH h1 h2
        apply propext
        show ω ∈ (⋂ r ∈ H, (Y r.1) ⁻¹' A r) ∩
            (ProbabilityTheory.increment Y s (s + t)) ⁻¹' B ↔
          ω ∈ S' ∩ T'
        simp only [hS'def, hT'def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
        constructor
        · rintro ⟨hSω, hTω⟩
          refine ⟨?_, ?_⟩
          · intro r hr
            rw [← hH r hr]
            exact hSω r hr
          · show (X (s + t) ω - X s ω) ∈ B
            rw [← h1, ← h2]
            exact hTω
        · rintro ⟨hSω, hTω⟩
          refine ⟨?_, ?_⟩
          · intro r hr
            rw [hH r hr]
            exact hSω r hr
          · show (Y (s + t) ω - Y s ω) ∈ B
            rw [h1, h2]
            exact hTω
      have hS : P (⋂ r ∈ H, (Y r.1) ⁻¹' A r) = P S' := by
        apply measure_congr
        filter_upwards [haeH] with ω hH
        apply propext
        show ω ∈ ⋂ r ∈ H, (Y r.1) ⁻¹' A r ↔ ω ∈ S'
        simp only [hS'def, Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro h r hr
          rw [← hH r hr]
          exact h r hr
        · intro h r hr
          rw [hH r hr]
          exact h r hr
      have hT : P ((ProbabilityTheory.increment Y s (s + t)) ⁻¹' B) = P T' := by
        apply measure_congr
        filter_upwards [hYae (s + t), hYae s] with ω h1 h2
        apply propext
        show ω ∈ (ProbabilityTheory.increment Y s (s + t)) ⁻¹' B ↔ ω ∈ T'
        simp only [hT'def, Set.mem_preimage]
        constructor
        · intro h
          show (X (s + t) ω - X s ω) ∈ B
          rw [← h1, ← h2]
          exact h
        · intro h
          show (Y (s + t) ω - Y s ω) ∈ B
          rw [h1, h2]
          exact h
      have hXT : P (S' ∩ T') = P S' * P T' := by
        have hInd := hXfin H
        have hS'meas : MeasurableSet[⨆ r ∈ H, MeasurableSpace.comap (X r.1) inferInstance] S' := by
          rw [hS'def]
          refine Finset.measurableSet_biInter H (fun r hr => ?_)
          exact (le_trans
            (le_iSup (fun _ : r ∈ H => MeasurableSpace.comap (X r.1) inferInstance) hr)
            (le_iSup (fun r => ⨆ _ : r ∈ H, MeasurableSpace.comap (X r.1) inferInstance) r)) _
            (MeasurableSpace.measurableSet_comap.mpr ⟨A r, hAmeas r, rfl⟩)
        have hT'meas : MeasurableSet[MeasurableSpace.comap
            (ProbabilityTheory.increment X s (s + t)) inferInstance] T' := by
          rw [hT'def]
          exact MeasurableSpace.measurableSet_comap.mpr ⟨B, hBmeas, rfl⟩
        exact (hInd.indepSet_of_measurableSet hS'meas hT'meas).measure_inter_eq_mul
      rw [hST, hXT, hS, hT]
    have hgen1 : (⨆ r ∈ G, MeasurableSpace.comap (Y r.1) inferInstance)
        = MeasurableSpace.generateFrom p1 := by
      apply le_antisymm
      · apply iSup_le; intro r; apply iSup_le; intro hr
        rw [MeasurableSpace.comap_eq_generateFrom]
        apply MeasurableSpace.generateFrom_le
        intro S hS
        rw [Set.mem_setOf_eq] at hS
        obtain ⟨B, hBmeas, rfl⟩ := hS
        rw [hp1def]
        refine MeasurableSpace.measurableSet_generateFrom ⟨{r}, fun _ => B,
          Finset.singleton_subset_iff.mpr hr, fun _ => hBmeas, ?_⟩
        ext ω
        simp
      · apply MeasurableSpace.generateFrom_le
        intro S hS
        rw [hp1def, Set.mem_setOf_eq] at hS
        obtain ⟨H, A, hHG, hAmeas, rfl⟩ := hS
        refine Finset.measurableSet_biInter H (fun r hr => ?_)
        exact (le_trans
          (le_iSup (fun _ : r ∈ G => MeasurableSpace.comap (Y r.1) inferInstance) (hHG hr))
          (le_iSup (fun r => ⨆ _ : r ∈ G, MeasurableSpace.comap (Y r.1) inferInstance) r)) _
          (MeasurableSpace.measurableSet_comap.mpr ⟨A r, hAmeas r, rfl⟩)
    have hgen2 : MeasurableSpace.comap (ProbabilityTheory.increment Y s (s + t)) inferInstance
        = MeasurableSpace.generateFrom p2 :=
      MeasurableSpace.comap_eq_generateFrom _ _
    exact IndepSets.indep
      (by apply iSup_le; intro r; apply iSup_le; intro hr; exact (hYmeas r.1).comap_le)
      ((hYincr_meas s (s + t)).comap_le)
      hp1 hp2 hgen1 hgen2 hIndepSets
  -- STEP 3: the full past of `Y` is independent of the future increment.
  have hYfull : Indep (⨆ r : {r : ℝ≥0 // r ≤ s}, MeasurableSpace.comap (Y r.1) inferInstance)
      (MeasurableSpace.comap (ProbabilityTheory.increment Y s (s + t)) inferInstance) P := by
    rw [iSup_eq_iSup_finset]
    apply indep_iSup_of_monotone
    · intro F
      exact hYfin F
    · intro F
      apply iSup_le; intro r; apply iSup_le; intro hr
      exact (hYmeas r.1).comap_le
    · exact (hYincr_meas s (s + t)).comap_le
    · intro F G hFG
      apply iSup_le; intro r
      apply iSup_le; intro hr
      exact le_trans
        (le_iSup (fun _ : r ∈ G => MeasurableSpace.comap (Y r.1) inferInstance) (hFG hr))
        (le_iSup (fun r => ⨆ _ : r ∈ G, MeasurableSpace.comap (Y r.1) inferInstance) r)
  -- STEP 4: the past σ-algebra is the comap of the path function.
  have hPast : MeasurableSpace.comap
        (fun p : Ω₀ × ℝ => fun r : {r : ℝ≥0 // r ≤ s} => p.2 + Y r.1 p.1) inferInstance
      = ⨆ r : {r : ℝ≥0 // r ≤ s},
          MeasurableSpace.comap (fun p : Ω₀ × ℝ => p.2 + Y r.1 p.1) inferInstance := by
    show MeasurableSpace.comap
        (fun p : Ω₀ × ℝ => fun r : {r : ℝ≥0 // r ≤ s} => p.2 + Y r.1 p.1)
        (⨆ r : {r : ℝ≥0 // r ≤ s},
          MeasurableSpace.comap (fun f : {r : ℝ≥0 // r ≤ s} → ℝ => f r) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun r => ?_
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
  -- STEP 5: transport to the product space under `law x`, removing the `x`-shift.
  have hshift : ∀ r : {r : ℝ≥0 // r ≤ s},
      MeasurableSpace.comap (fun ω : Ω₀ => x + Y r.1 ω) inferInstance
        = MeasurableSpace.comap (Y r.1) inferInstance := by
    intro r
    apply le_antisymm
    · rw [← measurable_iff_comap_le]
      exact measurable_const.add (comap_measurable (Y r.1))
    · rw [← measurable_iff_comap_le]
      have hsub : Measurable[MeasurableSpace.comap (fun ω : Ω₀ => x + Y r.1 ω) inferInstance]
          (fun ω => (x + Y r.1 ω) - x) :=
        (comap_measurable (fun ω : Ω₀ => x + Y r.1 ω)).sub measurable_const
      have heq2 : (fun ω => (x + Y r.1 ω) - x) = Y r.1 := by
        funext ω
        simp
      rwa [heq2] at hsub
  have e1 : (⨆ r : {r : ℝ≥0 // r ≤ s},
        MeasurableSpace.comap (fun p : Ω₀ × ℝ => p.2 + Y r.1 p.1) inferInstance).comap
        (fun ω : Ω₀ => (ω, x))
      = ⨆ r : {r : ℝ≥0 // r ≤ s},
        MeasurableSpace.comap (fun ω : Ω₀ => x + Y r.1 ω) inferInstance := by
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun r => ?_
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
  have e2 : (MeasurableSpace.comap
        (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1))
        inferInstance).comap (fun ω : Ω₀ => (ω, x))
      = MeasurableSpace.comap (ProbabilityTheory.increment Y s (s + t)) inferInstance := by
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
    congr 1
    funext ω
    simp only [ProbabilityTheory.increment, add_sub_add_left_eq_sub]
  rw [hPast, Indep_iff]
  intro A B hA hB
  have hAbound : (⨆ r : {r : ℝ≥0 // r ≤ s},
        MeasurableSpace.comap (fun p : Ω₀ × ℝ => p.2 + Y r.1 p.1) inferInstance)
        ≤ Prod.instMeasurableSpace :=
    iSup_le (fun r => ((measurable_snd.add ((hYmeas r.1).comp measurable_fst))).comap_le)
  have hBbound : MeasurableSpace.comap
        (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1)) inferInstance
        ≤ Prod.instMeasurableSpace :=
    ((measurable_snd.add ((hYmeas (s + t)).comp measurable_fst)).sub
      (measurable_snd.add ((hYmeas s).comp measurable_fst))).comap_le
  have hAamb : MeasurableSet[Prod.instMeasurableSpace] A := hAbound A hA
  have hBamb : MeasurableSet[Prod.instMeasurableSpace] B := hBbound B hB
  rw [Measure.map_apply (hΦmeas x) (hAamb.inter hBamb),
    Measure.map_apply (hΦmeas x) hAamb, Measure.map_apply (hΦmeas x) hBamb,
    Set.preimage_inter]
  have hIndep : Indep
      ((⨆ r : {r : ℝ≥0 // r ≤ s},
        MeasurableSpace.comap (fun p : Ω₀ × ℝ => p.2 + Y r.1 p.1) inferInstance).comap
        (fun ω : Ω₀ => (ω, x)))
      ((MeasurableSpace.comap
        (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1))
        inferInstance).comap (fun ω : Ω₀ => (ω, x))) P := by
    rw [e1, e2]
    simp only [hshift]
    exact hYfull
  rw [Indep_iff] at hIndep
  exact hIndep ((fun ω : Ω₀ => (ω, x)) ⁻¹' A) ((fun ω : Ω₀ => (ω, x)) ⁻¹' B)
    (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)
    (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)
