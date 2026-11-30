-- Prove2me | Theorems.hex_0d.hex_27.Thm_SheetDecomposition_BBase_exists_frac
-- name    : SheetDecomposition.BBase.exists_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:48.446262+00:00
-- url     : https://prove2.me/theorems/0d273dff-bab6-42d8-9a31-3330af18ac4d
-- title:
--   BBase: exists frac
-- statement:
--   The BBase construction uses the exists frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L46-L56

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

theorem SheetDecomposition.BBase.exists_frac {U : X.Opens} (hU : IsAffineOpen U) (q : Cpt ξ) (hq : q.1 ∈ U)
    (hg : genPt ξ ∈ U) {a : Ω} (ha : a ∈ regAt ξ q) :
    ∃ s t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal ∧ ev ξ U hg t * a = ev ξ U hg s := by sorry
