-- Prove2me | Theorems.hex_2b.hex_db.Thm_Formalism_IndefR_Fock_Skew_bdd_of_inv
-- name    : Formalism.IndefR.Fock.Skew.bdd_of_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:24.760333+00:00
-- url     : https://prove2.me/theorems/2bdb5312-b990-54ee-8742-6d9388df835b
-- title:
--   Skew: bdd of inv
-- statement:
--   The Skew construction uses the bdd of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L33-L40

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Skew.bdd_of_inv {S T : HSp D} (F : WO S T → ℂ) (hc : Continuous F) (hinv : ∀ (γ : ratL T S) w, F (γ +ᵥ w) = F w) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by sorry
