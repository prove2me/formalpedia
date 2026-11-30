-- Prove2me | Theorems.hex_32.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Num_tens_congr_at
-- name    : GlobalTheory.CompanionTheory.Ar.Num.tens_congr_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:11:30.457065+00:00
-- url     : https://prove2.me/theorems/3213a16d-ee6a-5e56-b6d4-12fe10dd43cd
-- title:
--   Num: tens congr at
-- statement:
--   The Num construction uses the tens congr at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagHeightBoundArithVar.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagHeightBoundArithVar.lean#L35-L37

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_27.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagHeightBoundArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V]
  [Module Ω V]

theorem GlobalTheory.CompanionTheory.Ar.Num.tens_congr_at {I : Type} [Fintype I] {Λ Λ' : I → Lat ξ Ω} (a : I → ℤ) {q : Cpt ξ}
    (hq : ∀ i, Λ i q = Λ' i q) : Lat.tens Λ a q = Lat.tens Λ' a q := by sorry
