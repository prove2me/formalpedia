-- Prove2me | Theorems.hex_21.hex_fb.Thm_GlobalTheory_TwSys_ResidualCompare_residual_bound_of_bound_on_sets
-- name    : GlobalTheory.TwSys.ResidualCompare.residual_bound_of_bound_on_sets
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:21.218822+00:00
-- url     : https://prove2.me/theorems/21fbd593-b08b-5560-ae30-ff4c320e8933
-- title:
--   Residual Compare: residual bound of bound on sets
-- statement:
--   The Residual Compare construction uses the residual bound of bound on sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L139-L140

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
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
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)

theorem GlobalTheory.TwSys.ResidualCompare.residual_bound_of_bound_on_sets (h : ∀ (i : X.Tw) (T : Set (X.Sig i)), ResidualBoundOn bkP i T) : ResidualBoundOddPrimes bkP := by sorry
