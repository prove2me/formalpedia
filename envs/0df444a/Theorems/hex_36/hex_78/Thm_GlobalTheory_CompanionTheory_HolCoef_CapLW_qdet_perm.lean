-- Prove2me | Theorems.hex_36.hex_78.Thm_GlobalTheory_CompanionTheory_HolCoef_CapLW_qdet_perm
-- name    : GlobalTheory.CompanionTheory.HolCoef.CapLW.qdet_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:00:47.305776+00:00
-- url     : https://prove2.me/theorems/3678f542-80e4-5e3d-8a96-8f273cdb2942
-- title:
--   Cap LW: qdet perm
-- statement:
--   The Cap LW construction uses the qdet perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L22-L33

import Mathlib
import Definitions.hex_26.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_HasDerivAtExpReal
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_98.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolCoef GlobalTheory.CompanionTheory.HolCoef.CapLW
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.CompanionTheory.HolCoef.CapLW.qdet_perm {E : Fin n → Fin n → A} (hE : GlRel E) (σ : Equiv.Perm (Fin n)) (u : ℂ) :
    qdet (fun a b => E (σ a) (σ b)) u = qdet E u := by sorry
