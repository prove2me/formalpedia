-- Prove2me | Theorems.hex_24.hex_ce.Thm_P2M_GlobalTheory_Cyc_Graded__root_pow_85c9825510bf
-- name    : P2M_GlobalTheory_Cyc_Graded__root_pow_85c9825510bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:01.402133+00:00
-- url     : https://prove2.me/theorems/24cebddf-92dd-5ea9-adcb-8fe083fad2db
-- title:
--   P2 M Global Theory Cyc Graded  root pow 85c9825510bf: P2 M Global Theory Cyc Graded  root pow 85c9825510bf
-- statement:
--   The P2 M Global Theory Cyc Graded  root pow 85c9825510bf construction uses the P2 M Global Theory Cyc Graded  root pow 85c9825510bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiGradedPieceIsoTwistedOC.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiGradedPieceIsoTwistedOC.lean#L73-L78

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Graded
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_Cyc_Graded__root_pow_85c9825510bf (m : ℕ) : AI.εroot m ^ (l ^ m) = AI.ε := by sorry

alias «GlobalTheory».«Cyc».«Graded».«εroot_pow» := P2M_GlobalTheory_Cyc_Graded__root_pow_85c9825510bf
