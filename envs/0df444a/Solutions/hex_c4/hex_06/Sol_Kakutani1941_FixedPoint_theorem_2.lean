-- Prove2me | solution 1 for Kakutani1941.FixedPoint.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:26:08.354227+00:00
-- url     : https://prove2.me/submissions/d6713a1c-69a8-4a52-81e5-fa1da14df506

import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

open Set Filter
open scoped Topology

private abbrev GameSpace (m n : ℕ) := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

theorem solution {m n : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {L : Set (EuclideanSpace ℝ (Fin n))}
    (hKbounded : Bornology.IsBounded K) (hKclosed : IsClosed K) (hKconvex : Convex ℝ K)
    (hKnonempty : K.Nonempty)
    (hLbounded : Bornology.IsBounded L) (hLclosed : IsClosed L) (hLconvex : Convex ℝ L)
    (U V : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (hUclosed : IsClosed U) (hVclosed : IsClosed V)
    (_hUsub : U ⊆ K ×ˢ L) (_hVsub : V ⊆ K ×ˢ L)
    (hUsec : ∀ x₀ ∈ K,
      {y | y ∈ L ∧ (x₀, y) ∈ U}.Nonempty ∧ IsClosed {y | y ∈ L ∧ (x₀, y) ∈ U} ∧
        Convex ℝ {y | y ∈ L ∧ (x₀, y) ∈ U})
    (hVsec : ∀ y₀ ∈ L,
      {x | x ∈ K ∧ (x, y₀) ∈ V}.Nonempty ∧ IsClosed {x | x ∈ K ∧ (x, y₀) ∈ V} ∧
        Convex ℝ {x | x ∈ K ∧ (x, y₀) ∈ V}) :
    (U ∩ V).Nonempty := by
  let S : Set (GameSpace m n) := K ×ˢ L
  obtain ⟨x, hx⟩ := hKnonempty
  obtain ⟨y, hy⟩ := (hUsec x hx).1
  have hSne : S.Nonempty := ⟨(x, y), hx, hy.1⟩
  have hSc : IsCompact S := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKclosed, hKbounded⟩).prod
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hLclosed, hLbounded⟩)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let F (z : GameSpace m n) : Set (GameSpace m n) :=
    {a | a ∈ K ∧ (a, z.2) ∈ V} ×ˢ {b | b ∈ L ∧ (z.1, b) ∈ U}
  have hfsub (z : GameSpace m n) : F z ⊆ S := fun _ h => ⟨h.1.1, h.2.1⟩
  have hF : UpperHemicontinuousOn F S := by
    apply UpperHemicontinuousOn.of_forall_isOpen
    intro z _ O hO hFz
    let vMap (w : GameSpace m n × S) : GameSpace m n := (w.2.val.1, w.1.2)
    let uMap (w : GameSpace m n × S) : GameSpace m n := (w.1.1, w.2.val.2)
    let sMap (w : GameSpace m n × S) : GameSpace m n := w.2.val
    let bad : Set (GameSpace m n × S) := (vMap ⁻¹' V ∩ uMap ⁻¹' U) ∩ sMap ⁻¹' Oᶜ
    have hbad : IsClosed bad := by
      apply IsClosed.inter
      · exact (hVclosed.preimage (by fun_prop : Continuous vMap)).inter
          (hUclosed.preimage (by fun_prop : Continuous uMap))
      · exact hO.isClosed_compl.preimage (by fun_prop : Continuous sMap)
    have hbadImage : IsClosed (Prod.fst '' bad) := isClosedMap_fst_of_compactSpace _ hbad
    have not_bad (w : GameSpace m n) : w ∉ Prod.fst '' bad ↔ F w ⊆ O := by
      constructor
      · intro h a ha
        by_contra hna
        exact h ⟨(w, ⟨a, hfsub w ha⟩), ⟨⟨ha.1.2, ha.2.2⟩, hna⟩, rfl⟩
      · rintro h ⟨⟨w', a⟩, ha, rfl⟩
        exact ha.2 (h ⟨⟨a.property.1, ha.1.1⟩, ⟨a.property.2, ha.1.2⟩⟩)
    have hz : z ∈ (Prod.fst '' bad)ᶜ := (not_bad z).2 hFz
    have ht : ∀ᶠ w in 𝓝[S] z, w ∈ (Prod.fst '' bad)ᶜ :=
      mem_nhdsWithin_of_mem_nhds (hbadImage.isOpen_compl.mem_nhds hz)
    exact ht.mono fun w hw => (not_bad w).1 hw
  obtain ⟨z, _, hz⟩ := FanGlicksberg.kakutani_fan_glicksberg S hSne hSc (hKconvex.prod hLconvex) F hF
    (fun z _ => hfsub z)
    (fun z hz => ((hVsec z.2 hz.2).1).prod ((hUsec z.1 hz.1).1))
    (fun z hz => ((hVsec z.2 hz.2).2.2).prod ((hUsec z.1 hz.1).2.2))
    (fun z hz => ((hVsec z.2 hz.2).2.1).prod ((hUsec z.1 hz.1).2.1))
  exact ⟨z, hz.2.2, hz.1.2⟩
