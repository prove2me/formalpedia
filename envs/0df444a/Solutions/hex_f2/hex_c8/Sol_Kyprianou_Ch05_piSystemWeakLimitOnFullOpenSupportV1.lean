-- Prove2me | solution 1 for Kyprianou.Ch05.piSystemWeakLimitOnFullOpenSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:27:04.95837+00:00
-- url     : https://prove2.me/submissions/c08d5652-0782-4afa-a14f-f5db8979219f

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- A local pi-system on full open support determines weak convergence. -/
theorem solution {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (hD : IsOpen D)
    (hfull : (R : Measure X) Dᶜ = 0) (S : Set (Set X))
    (hS : IsPiSystem S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (hsmall : ∀ (G : Set X), IsOpen G → ∀ x ∈ G ∩ D,
      ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ G ∩ D)
    (hlim : ∀ s ∈ S, Tendsto (fun i => M i s) l (nhds (R s))) :
    Tendsto M l (nhds R) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).2 (fun r hr => ?_)
  have hRG : R (G ∩ D) = R G := by
    change ((R : Measure X) (G ∩ D)).toNNReal = ((R : Measure X) G).toNNReal
    rw [measure_inter_conull hfull]
  have hrt : r < R (G ∩ D) := hRG ▸ hr
  have hh : ∀ (x : ↥(G ∩ D)), ∃ s ∈ S, s ∈ nhds (x : X) ∧ s ⊆ G ∩ D :=
    fun x => hsmall G hG x x.2
  choose! s hsS hs_nhds hsG using hh
  rcases TopologicalSpace.isOpen_iUnion_countable (fun i => interior (s i))
      (fun _ => isOpen_interior) with ⟨T₀,hcount,hT₀⟩
  let T := s '' T₀
  have hTS : T ⊆ S := by rintro _ ⟨i,_,rfl⟩; exact hsS i
  have hc : T.Countable := hcount.image s
  have hT : ⋃ t ∈ T, t = G ∩ D := by
    refine Subset.antisymm (by simp [T]; grind) ?_
    have hcover : G ∩ D ⊆ ⋃ i, interior (s i) := by
      intro y hy
      apply mem_iUnion.mpr
      exact ⟨(⟨y,hy⟩ : ↥(G ∩ D)),mem_interior_iff_mem_nhds.2 (hs_nhds ⟨y,hy⟩)⟩
    apply hcover.trans
    rw [← hT₀]
    unfold T
    rw [biUnion_image]
    exact iUnion₂_mono fun i j => interior_subset
  have hne : T.Nonempty := by
    contrapose! hrt
    simp [← hT,hrt]
  obtain ⟨f,hf⟩ := hc.exists_eq_range hne
  have hGeq : G ∩ D = ⋃ n, f n := by simp [← hT,hf]
  have hconv : Tendsto (fun i => R (accumulate f i)) atTop
      (nhds (R (⋃ i, f i))) :=
    ProbabilityMeasure.tendsto_measure_iUnion_accumulate
  rw [← hGeq] at hconv
  obtain ⟨n,hn⟩ := ((tendsto_order.1 hconv).1 r hrt).exists
  let K := (Finset.range (n+1)).image f
  have hKS : ∀ t ∈ K, t ∈ S := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hTS (hf ▸ mem_range_self i)
  have hmass : r < R (⋃ t ∈ K,t) := by
    convert hn using 2
    simp [K,accumulate_def]
  have hsub : (⋃ t ∈ K,t) ⊆ G := by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have hmem : z ∈ G ∩ D := by
      rw [hGeq]
      exact mem_iUnion.mpr ⟨i,hzt⟩
    exact hmem.1
  have hK := hS.tendsto_probabilityMeasure_biUnion hKS hmeas hlim
  filter_upwards [(tendsto_order.1 hK).1 r hmass] with i hi
  exact hi.trans_le (ProbabilityMeasure.apply_mono _ hsub)
