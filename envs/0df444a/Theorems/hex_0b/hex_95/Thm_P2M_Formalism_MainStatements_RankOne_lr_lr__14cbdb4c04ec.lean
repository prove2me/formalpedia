-- Prove2me | Theorems.hex_0b.hex_95.Thm_P2M_Formalism_MainStatements_RankOne_lr_lr__14cbdb4c04ec
-- name    : P2M_Formalism_MainStatements_RankOne_lr_lr__14cbdb4c04ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:37.266362+00:00
-- url     : https://prove2.me/theorems/0b95a6e1-5a1f-56f6-ab98-015467fcbe2b
-- title:
--   P2 M Formalism Main Statements Rank One lr lr  14cbdb4c04ec: P2 M Formalism Main Statements Rank One lr lr  14cbdb4c04ec
-- statement:
--   The P2 M Formalism Main Statements Rank One lr lr  14cbdb4c04ec construction uses the P2 M Formalism Main Statements Rank One lr lr  14cbdb4c04ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L37-L42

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

theorem P2M_Formalism_MainStatements_RankOne_lr_lr__14cbdb4c04ec {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : IsUnit γ.det) (x : Mt k r) : lr γ⁻¹ γ (lr γ γ⁻¹ x) = x := by sorry

alias «Formalism».«MainStatements».«RankOne».«lr_lr'» := P2M_Formalism_MainStatements_RankOne_lr_lr__14cbdb4c04ec
