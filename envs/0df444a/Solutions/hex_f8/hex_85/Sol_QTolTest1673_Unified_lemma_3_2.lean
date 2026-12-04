-- Prove2me | solution 1 for QTolTest1673.Unified.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:54:43.616528+00:00
-- url     : https://prove2.me/submissions/7f7833e6-a221-4514-95b9-59091f68a77a

import Definitions.hex_5f.hex_36.Def_QTolTest1673_Unified_Classes

open FourierDimTesting102.Quantum QTolTest1673.Unified

theorem qtl32_finrank_coordSubspace_le {n : ℕ} (T : Finset (Fin n)) :
    Module.finrank (ZMod 2) (coordSubspace T) ≤ T.card := by
  classical
  have hle : coordSubspace T ≤
      Submodule.span (ZMod 2) ((T.image fun i => (Pi.single i (1 : ZMod 2) : V n) : Set (V n))) := by
    intro u hu
    have hu' : u = ∑ i ∈ T, u i • (Pi.single i (1 : ZMod 2) : V n) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hj
      · rfl
      · by_contra h
        exact hj (hu j h)
    rw [hu']
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩)
  calc Module.finrank (ZMod 2) (coordSubspace T)
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          ((T.image fun i => (Pi.single i (1 : ZMod 2) : V n) : Set (V n)))) :=
        Submodule.finrank_mono hle
    _ ≤ (T.image fun i => (Pi.single i (1 : ZMod 2) : V n)).card := finrank_span_finset_le_card _
    _ ≤ T.card := Finset.card_image_le

theorem qtl32_famJunta_sub_famDim (n k : ℕ) : famJunta n k ⊆ famDim n k := by
  rintro W ⟨T, hT, rfl⟩
  exact (qtl32_finrank_coordSubspace_le T).trans hT

theorem qtl32_shatters_mono {X : Type*} {H H' : Set (X → Bool)} (h : H ⊆ H') {C : Finset X}
    (hC : UnderstandingML.Shatters H C) : UnderstandingML.Shatters H' C := by
  intro g
  obtain ⟨f, hf, hfg⟩ := hC g
  exact ⟨f, h hf, hfg⟩

theorem qtl32_card_le {n k : ℕ} (C : Finset (V n))
    (hC : UnderstandingML.Shatters (indicatorFamily (famDim n k)) C) : C.card ≤ k := by
  classical
  have hli : LinearIndependent (ZMod 2) (fun c : C => (c : V n)) := by
    rw [linearIndependent_iff_notMem_span]
    intro c
    obtain ⟨h, ⟨W, -, rfl⟩, hW⟩ := hC (fun d => decide (d ≠ c))
    have hsub : (fun d : C => (d : V n)) '' (Set.univ \ {c}) ⊆ W := by
      rintro _ ⟨d, hd, rfl⟩
      have := hW d
      have hdc : d ≠ c := by simpa using hd
      simpa [hdc] using this
    intro hmem
    have hc := hW c
    simp only [ne_eq, not_true_eq_false, decide_false, decide_eq_false_iff_not] at hc
    exact hc (Submodule.span_le.mpr hsub hmem)
  obtain ⟨h, ⟨W, hWk, rfl⟩, hW⟩ := hC (fun _ => true)
  have hsub : Set.range (fun c : C => (c : V n)) ⊆ W := by
    rintro _ ⟨d, rfl⟩
    simpa using hW d
  have hcard := (linearIndependent_iff_card_eq_finrank_span.mp hli)
  rw [Fintype.card_coe] at hcard
  rw [hcard]
  exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans hWk

theorem qtl32_vc_le {n k : ℕ} (F : Set (Submodule (ZMod 2) (V n))) (hF : F ⊆ famDim n k) :
    UnderstandingML.vcDim (indicatorFamily F) ≤ k := by
  unfold UnderstandingML.vcDim
  refine iSup₂_le fun C hC => ?_
  exact_mod_cast qtl32_card_le C (qtl32_shatters_mono (Set.image_mono hF) hC)

theorem qtl32_vc_ge {n k : ℕ} (hkn : k ≤ n) (F : Set (Submodule (ZMod 2) (V n)))
    (hF : famJunta n k ⊆ F) : (k : ℕ∞) ≤ UnderstandingML.vcDim (indicatorFamily F) := by
  classical
  let e : Fin k → V n := fun j => Pi.single (Fin.castLE hkn j) (1 : ZMod 2)
  have he : ∀ j i, e j i ≠ 0 ↔ i = Fin.castLE hkn j := by
    intro j i
    by_cases h : i = Fin.castLE hkn j
    · subst h; simp [e]
    · simp [e, h]
  have einj : Function.Injective e := by
    intro a b hab
    have h1 := (he a (Fin.castLE hkn a)).mpr rfl
    rw [hab, he] at h1
    exact Fin.castLE_injective hkn h1
  let C : Finset (V n) := Finset.univ.map ⟨e, einj⟩
  have hC : UnderstandingML.Shatters (indicatorFamily F) C := by
    intro g
    let T : Finset (Fin n) := (Finset.univ.filter fun j : Fin k =>
      g ⟨e j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩ = true).map (Fin.castLEEmb hkn)
    have hT : T.card ≤ k := by
      simp only [T, Finset.card_map]
      exact (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨fun u => decide (u ∈ coordSubspace T),
      ⟨coordSubspace T, hF ⟨T, hT, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    show decide (e j ∈ coordSubspace T) = g ⟨e j, hc⟩
    have : e j ∈ coordSubspace T ↔ g ⟨e j, hc⟩ = true := by
      rw [mem_coordSubspace]
      constructor
      · intro h
        have := h (Fin.castLE hkn j) ((he j _).mpr rfl)
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castLEEmb_apply] at this
        obtain ⟨j', hj', hjj⟩ := this
        have := Fin.castLE_injective hkn hjj
        subst this
        exact hj'
      · intro hg i hi
        rw [he] at hi
        subst hi
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castLEEmb_apply]
        exact ⟨j, hg, rfl⟩
    by_cases hg : g ⟨e j, hc⟩ = true
    · simp [this.mpr hg, hg]
    · have : e j ∉ coordSubspace T := fun h => hg (this.mp h)
      simp only [this, decide_false]
      simpa using hg
  unfold UnderstandingML.vcDim
  refine le_iSup₂_of_le C hC ?_
  simp [C]

theorem solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    UnderstandingML.vcDim (indicatorFamily (famDim n k)) = k ∧
      UnderstandingML.vcDim (indicatorFamily (famJunta n k)) = k :=
  ⟨le_antisymm (qtl32_vc_le _ subset_rfl) (qtl32_vc_ge hkn.le _ (qtl32_famJunta_sub_famDim n k)),
   le_antisymm (qtl32_vc_le _ (qtl32_famJunta_sub_famDim n k)) (qtl32_vc_ge hkn.le _ subset_rfl)⟩
