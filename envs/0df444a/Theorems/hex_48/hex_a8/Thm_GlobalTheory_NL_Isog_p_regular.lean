-- Prove2me | Theorems.hex_48.hex_a8.Thm_GlobalTheory_NL_Isog_p_regular
-- name    : GlobalTheory.NL.Isog.p_regular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:00:53.613231+00:00
-- url     : https://prove2.me/theorems/48a837d6-6bf7-5b7a-a311-3dd02877529d
-- title:
--   Isog: p regular
-- statement:
--   The Isog construction uses the p regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulIntegralBis.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulIntegralBis.lean#L117-L123

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfPowSmulMem
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIntegralBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Isog
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l)

theorem GlobalTheory.NL.Isog.p_regular (a : ↥(OL LL)) (ha : (((P.PD K).p : ℕ) : ↥(OL LL)) * a = 0) : a = 0 := by sorry
