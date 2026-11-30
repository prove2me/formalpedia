-- Prove2me | solution 1 for SheetDecomposition.BBase.regAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:27.485328+00:00
-- url     : https://prove2.me/submissions/7149bc00-68d4-4dba-aff5-1dcfa31d6bf7

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec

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
namespace SheetDecomposition.BBase
theorem _root_.solution {p q : Cpt ξ} (h : q.1 ⤳ p.1) : regAt ξ p ≤ regAt ξ q := by
  rintro _ ⟨g, rfl⟩
  refine ⟨X.presheaf.stalkSpecializes h g, ?_⟩
  have := congrArg (fun φ => φ.hom g) (X.presheaf.stalkSpecializes_comp q.2 h)
  exact congrArg (Scheme.stalkClosedPointTo ξ).hom this
end SheetDecomposition.BBase
