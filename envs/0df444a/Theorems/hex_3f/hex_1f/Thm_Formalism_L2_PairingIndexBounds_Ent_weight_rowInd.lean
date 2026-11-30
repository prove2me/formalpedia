-- Prove2me | Theorems.hex_3f.hex_1f.Thm_Formalism_L2_PairingIndexBounds_Ent_weight_rowInd
-- name    : Formalism.L2.PairingIndexBounds.Ent.weight_rowInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:35:45.534129+00:00
-- url     : https://prove2.me/theorems/3f1fe5b4-b7dc-4976-9df2-fffd49ae5de3
-- title:
--   Ent: weight row Ind
-- statement:
--   The Ent construction uses the weight row Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L93-L98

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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.PairingIndexBounds.Ent.weight_rowInd {n : ℕ} (a : Fin n) (d : Fin n × Fin n →₀ ℕ) :
    Finsupp.weight (rowInd a) d = ((∑ v ∈ d.support, if v.1 = a then d v else 0 : ℕ) : ℤ) := by sorry
