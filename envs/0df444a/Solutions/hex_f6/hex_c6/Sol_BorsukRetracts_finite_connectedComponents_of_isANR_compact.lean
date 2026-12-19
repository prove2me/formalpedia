-- Prove2me | solution 1 for BorsukRetracts.finite_connectedComponents_of_isANR_compact
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T07:40:47.057272+00:00
-- url     : https://prove2.me/submissions/9c9458f8-ace3-4abf-9bd6-1706545f89d2

import Mathlib
import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs

open BorsukRetracts

private lemma interval_lpc : LocallyPathConnectedSpace (Set.Icc (0 : ℝ) 1) := by
  exact (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

private lemma cube_lc : LocallyConnectedSpace (ℕ → Set.Icc (0 : ℝ) 1) := by
  letI : LocallyPathConnectedSpace (Set.Icc (0 : ℝ) 1) := interval_lpc
  infer_instance

theorem solution {X : Type} [TopologicalSpace X]
    (hX : IsANR ClassCompactMetrizable.{0} X) :
    Finite (ConnectedComponents X) := by
  have hXm : ClassMetrizable X := hX.1.1
  letI : TopologicalSpace.PseudoMetrizableSpace X := hXm.1
  letI : T2Space X := hXm.2
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  letI : CompactSpace X := hX.1.2
  letI : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.isSeparable
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let Q := ℕ → Set.Icc (0 : ℝ) 1
  have hQ : ClassCompactMetrizable Q := by
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hec : Topology.IsClosedEmbedding e := by
    exact he.continuous.isClosedEmbedding he.injective
  obtain ⟨U, hUo, hsub, r, hr⟩ := hX.2 Q hQ e hec
  have hlc : LocallyConnectedSpace X := by
    letI : LocallyConnectedSpace Q := cube_lc
    letI : LocallyConnectedSpace U := hUo.locallyConnectedSpace
    let e' : X ≃ₜ Set.range e := he.toHomeomorph
    let s : Set.range e → U := fun a => ⟨a.1, hsub a.2⟩
    have hs : Continuous s := continuous_subtype_val.subtype_mk _
    have hsec : ∀ a : Set.range e, r (s a) = a := hr
    have hq : Topology.IsQuotientMap (r : U → Set.range e) :=
      Topology.IsQuotientMap.of_inverse hs r.continuous hsec
    letI : LocallyConnectedSpace (Set.range e) := hq.locallyConnectedSpace
    exact e'.locallyConnectedSpace
  letI : LocallyConnectedSpace X := hlc
  infer_instance
