-- Prove2me | Theorems.hex_2d.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResidualLatticeSetting_setting_of_auxiliaryPrimes
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.setting_of_auxiliaryPrimes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:19:37.515794+00:00
-- url     : https://prove2.me/theorems/2dfc5a78-b5cc-4b2b-8724-9fdbcefa4fba
-- title:
--   Residual Lattice Setting: setting of auxiliary Primes
-- statement:
--   The Residual Lattice Setting construction uses the setting of auxiliary Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L81-L98

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ad.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTameInertiaElementAtTwistPrime
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)
variable (X)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.setting_of_auxiliaryPrimes (i : X.Tw) (M : ℕ) (hM : 1 ≤ M) (A : Finset (PlE D.host)) {ι : Type} (P : ι → PlE D.host)
    (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (Q : Finset (PlE D.host))
    (h : SlopeTestRemainingChoices X i M A P d) (hQ : IsQ P Q) : HidaSetting X i M P Q d := by sorry
