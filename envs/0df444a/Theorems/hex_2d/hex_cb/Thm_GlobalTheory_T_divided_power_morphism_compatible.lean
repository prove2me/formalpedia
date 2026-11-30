-- Prove2me | Theorems.hex_2d.hex_cb.Thm_GlobalTheory_T_divided_power_morphism_compatible
-- name    : GlobalTheory.T.divided_power_morphism_compatible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:18.082593+00:00
-- url     : https://prove2.me/theorems/2dcba6d6-e04e-5d52-bcb2-bebdb7aa24f6
-- title:
--   T: divided power morphism compatible
-- statement:
--   The T construction uses the divided power morphism compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerMorphismCompatibleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerMorphismCompatibleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fa.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatible
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ff.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divided_power_morphism_compatible : ∀ {S : Type} [CommRing S] {S' E E' : Type} [CommRing S'] [CommRing E] [CommRing E'] (π : S →+* E) (π' : S' →+* E') (I : Ideal S) (I' : Ideal S') {J : Ideal E} {J' : Ideal E'} (δ : DividedPowers J) (δ' : DividedPowers J') (F₀ : S →+* S') (F : E →+* E'), Function.Surjective π → PdI I → IsPd π I δ → IsPd π' I' δ' → (∀ x ∈ I, F₀ x ∈ I') → (∀ x, F (π x) = π' (F₀ x)) → DividedPowers.IsDPMorphism δ δ' F := by sorry
