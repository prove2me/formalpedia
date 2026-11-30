-- Prove2me | Theorems.hex_2b.hex_58.Thm_Formalism_MainNotions_J_log_absNorm_Iu
-- name    : Formalism.MainNotions.J.log_absNorm_Iu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:48.381489+00:00
-- url     : https://prove2.me/theorems/2b5814e8-53dc-5731-9dcb-fc510153d1a2
-- title:
--   J: log abs Norm Iu
-- statement:
--   The J construction uses the log abs Norm Iu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L358-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L358-L378

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.log_absNorm_Iu (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) :
    Real.log ((FractionalIdeal.absNorm (DV.Iu D L u) : ℚ) : ℝ) =
      -∑ w ∈ L.supp, (⌊DV.ur D w (L.sg u w)⌋ : ℝ) * Real.log (Ideal.absNorm (D.plEq w).asIdeal : ℝ) := by sorry
