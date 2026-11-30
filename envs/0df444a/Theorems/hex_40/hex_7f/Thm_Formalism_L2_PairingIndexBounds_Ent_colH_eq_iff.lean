-- Prove2me | Theorems.hex_40.hex_7f.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_eq_iff
-- name    : Formalism.L2.PairingIndexBounds.Ent.colH_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:26.996037+00:00
-- url     : https://prove2.me/theorems/407f16cd-33b8-50e2-a5b6-28136cd2e6c6
-- title:
--   Ent: col H eq iff
-- statement:
--   The Ent construction uses the col H eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L297-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L297-L322

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend

theorem Formalism.L2.PairingIndexBounds.Ent.colH_eq_iff {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν) (k : ℕ) (s : Fin n) :
    colH ν k = s.val + 1 ↔ nuNext ν s ≤ k ∧ k < ν s := by sorry
