-- Prove2me | Theorems.hex_22.hex_d9.Thm_SheetDecomposition_BBase_primeIdealOf_fromSpec
-- name    : SheetDecomposition.BBase.primeIdealOf_fromSpec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:07:13.804998+00:00
-- url     : https://prove2.me/theorems/22d9651a-6139-43ae-9c38-cefa818bb620
-- title:
--   BBase: prime Ideal Of from Spec
-- statement:
--   The BBase construction uses the prime Ideal Of from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L58-L61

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

theorem SheetDecomposition.BBase.primeIdealOf_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U))
    (hy : hU.fromSpec y ∈ U) : hU.primeIdealOf ⟨hU.fromSpec y, hy⟩ = y := by sorry
