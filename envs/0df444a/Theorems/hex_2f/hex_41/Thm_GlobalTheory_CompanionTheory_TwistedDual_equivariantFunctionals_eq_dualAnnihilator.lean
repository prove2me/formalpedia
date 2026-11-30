-- Prove2me | Theorems.hex_2f.hex_41.Thm_GlobalTheory_CompanionTheory_TwistedDual_equivariantFunctionals_eq_dualAnnihilator
-- name    : GlobalTheory.CompanionTheory.TwistedDual.equivariantFunctionals_eq_dualAnnihilator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:54:59.005074+00:00
-- url     : https://prove2.me/theorems/2f41c6fb-e367-5775-9839-780074b82749
-- title:
--   Twisted Dual: equivariant Functionals eq dual Annihilator
-- statement:
--   The Twisted Dual construction uses the equivariant Functionals eq dual Annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L28-L46

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedDual
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TwistedDual.equivariantFunctionals_eq_dualAnnihilator (ρ : Representation ℂ G V) (N : Subgroup G)
    (θ : N →* ℂˣ) :
    GroundTheory.Automorphic.Whittaker.equivariantFunctionals ρ (fun u : N => ((θ u : ℂˣ) : ℂ)) =
      (twKer ρ N θ).dualAnnihilator := by sorry
