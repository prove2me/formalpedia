-- Prove2me | Theorems.hex_03.hex_d9.Thm_Formalism_MainStatements_RankOne_lr_lr
-- name    : Formalism.MainStatements.RankOne.lr_lr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:10.22802+00:00
-- url     : https://prove2.me/theorems/03d99c91-55ac-5406-be41-ff3304609a6b
-- title:
--   Rank One: lr lr
-- statement:
--   The Rank One construction uses the lr lr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L30-L35

import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_ff.hex_bc.Def_CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}

theorem Formalism.MainStatements.RankOne.lr_lr {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : IsUnit γ.det) (x : Mt k r) : lr γ γ⁻¹ (lr γ⁻¹ γ x) = x := by sorry
