-- Prove2me | solution 1 for SheetDecomposition.BBase.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:22.180144+00:00
-- url     : https://prove2.me/submissions/06b7b35e-3820-45ea-a41f-d5e7f932c149

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Theorems.hex_c0.hex_e7.Thm_SheetDecomposition_BBase_ev_injective
import Theorems.hex_0d.hex_da.Thm_SheetDecomposition_BBase_ev_mem
import Theorems.hex_5f.hex_32.Thm_SheetDecomposition_BBase_mem_range_ev
import Theorems.hex_8d.hex_fd.Thm_SheetDecomposition_BBase_mem_regAt_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace SheetDecomposition.BBase
theorem _root_.solution (h : CoordTie o ξ x) (c : κ) (hc : x c ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hg : genPt ξ ∈ U),
      (∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩) ∧ Function.Injective (ev ξ U hg) ∧
      ∀ a, a ∈ (ev ξ U hg).range ↔ a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
  obtain ⟨U, hU, hm⟩ := h.affine c hc
  have hg : genPt ξ ∈ U := (hm _).2 ⟨specializes_rfl, hc, fun _ => mem_regAt_gen h.gen _⟩
  have hs : ∀ q ∈ U, genPt ξ ⤳ q := fun q hq => ((hm q).1 hq).1
  refine ⟨U, hU, hg, hm, ev_injective h.gen U hg hs, fun a => ?_⟩
  rw [h.ring c hc]
  constructor
  · rintro ⟨s, rfl⟩ p hp
    exact ev_mem p U ((hm _).2 ⟨p.2, hp⟩) hg s
  · intro ha
    exact mem_range_ev hU hg hs fun q hq => ha _ ((hm q).1 hq).2
end SheetDecomposition.BBase
