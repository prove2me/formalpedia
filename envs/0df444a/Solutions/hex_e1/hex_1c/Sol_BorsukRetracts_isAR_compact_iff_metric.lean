-- Prove2me | solution 1 for BorsukRetracts.isAR_compact_iff_metric
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T07:58:24.040583+00:00
-- url     : https://prove2.me/submissions/22bc0166-9ad2-4c0d-8b8a-e8dd0258c661

import Mathlib
import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs

open BorsukRetracts

theorem solution {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsAR ClassCompactMetrizable.{0} X ↔ IsAR ClassMetrizable.{0} X := by
  constructor
  · intro hAR
    letI : TopologicalSpace.PseudoMetrizableSpace X := hX.1.1
    letI : T2Space X := hX.1.2
    letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    letI : CompactSpace X := hX.2
    letI : TopologicalSpace.SeparableSpace X :=
      TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.isSeparable
    let Q := ℕ → Set.Icc (0 : ℝ) 1
    have hQ : ClassCompactMetrizable Q :=
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
    have hec : Topology.IsClosedEmbedding e := he.continuous.isClosedEmbedding he.injective
    obtain ⟨r, hr⟩ := hAR.2 Q hQ e hec
    let e' : X ≃ₜ Set.range e := he.toHomeomorph
    refine ⟨hX.1, ?_⟩
    intro Y _ hY A hA
    letI : TopologicalSpace.PseudoMetrizableSpace Y := hY.1
    letI : T2Space Y := hY.2
    letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    letI : NormalSpace Y := inferInstance
    letI : TietzeExtension Q := inferInstance
    let A' : X ≃ₜ Set.range A := hA.isEmbedding.toHomeomorph
    let g : C(Set.range A, Q) :=
      ⟨fun a => e (A'.symm a), he.continuous.comp A'.symm.continuous⟩
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hA.isClosed_range g
    let R : C(Y, Set.range A) :=
      (⟨A', A'.continuous⟩ : C(X, Set.range A)).comp
        ((⟨e'.symm, e'.symm.continuous⟩ : C(Set.range e, X)).comp (r.comp G))
    refine ⟨R, ?_⟩
    intro a
    change A' (e'.symm (r (G a))) = a
    have hGA : G a = e (A'.symm a) :=
      congrArg (fun k : C(Set.range A, Q) => k a) hG
    rw [hGA]
    have hh := hr ⟨e (A'.symm a), ⟨A'.symm a, rfl⟩⟩
    rw [hh]
    have h2 : e'.symm ⟨e (A'.symm a), ⟨A'.symm a, rfl⟩⟩ = A'.symm a :=
      e'.symm_apply_apply _
    rw [h2]
    exact A'.apply_symm_apply a
  · intro hAR
    refine ⟨hX, ?_⟩
    intro Y _ hY e he
    exact hAR.2 Y hY.1 e he
