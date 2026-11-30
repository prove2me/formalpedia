-- Prove2me | Theorems.hex_3c.hex_39.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResidualLatticeSetting_selmerMatrixAuxiliaryPrimes_of_selMatrix
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.selmerMatrixAuxiliaryPrimes_of_selMatrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:28:06.796511+00:00
-- url     : https://prove2.me/theorems/3c394a2b-8404-4f0f-aad4-891f872c2a05
-- title:
--   Residual Lattice Setting: selmer Matrix Auxiliary Primes of sel Matrix
-- statement:
--   The Residual Lattice Setting construction uses the selmer Matrix Auxiliary Primes of sel Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L100-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L100-L108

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.selmerMatrixAuxiliaryPrimes_of_selMatrix (h : SelMatrix bkP) : SelmerMatrixChosenPrimes bkP := by sorry
