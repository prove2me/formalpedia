-- Prove2me | Theorems.hex_43.hex_cb.Thm_Formalism_MainStatements_RankOne_root_haar
-- name    : Formalism.MainStatements.RankOne.root_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:00.84745+00:00
-- url     : https://prove2.me/theorems/43cb1658-14cf-54d1-9a5e-ee850af6b73b
-- title:
--   Rank One: root haar
-- statement:
--   The Rank One construction uses the root haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean#L136-L154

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

theorem Formalism.MainStatements.RankOne.root_haar (hk : 1 ≤ k) (L : LocBessel k r) (hc : L.c ≠ 0) {γ : Point ℂ (r + 1)} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    {μR : Measure (Mt k r)} (hrep : IsPtRep L γ g) (hroot : IsRootMeas L γ g μR) : IsHaarOn (RStab k r g) μR := by sorry
