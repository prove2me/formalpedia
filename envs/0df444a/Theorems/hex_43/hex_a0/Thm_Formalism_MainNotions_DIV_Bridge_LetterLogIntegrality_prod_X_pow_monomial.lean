-- Prove2me | Theorems.hex_43.hex_a0.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_prod_X_pow_monomial
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.prod_X_pow_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:23:46.482049+00:00
-- url     : https://prove2.me/theorems/43a01bce-ddf9-5711-a831-58011754fa67
-- title:
--   Letter Log Integrality: prod X pow monomial
-- statement:
--   The Letter Log Integrality construction uses the prod X pow monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L34-L40

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.prod_X_pow_monomial {σ K : Type} [Field K] [DecidableEq σ] (d : σ →₀ ℕ) :
    (d.prod fun s k => (MvPowerSeries.X s : MvPowerSeries σ K) ^ k) = MvPowerSeries.monomial d 1 := by sorry
