-- Prove2me | Theorems.hex_06.hex_e0.Thm_P2M_GlobalTheory_UnramifiedCrys__A_zlW_5886923879f7
-- name    : P2M_GlobalTheory_UnramifiedCrys__A_zlW_5886923879f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:21.654625+00:00
-- url     : https://prove2.me/theorems/06e01978-22b1-5b67-96ba-7e8e309c5cbf
-- title:
--   P2 M Global Theory Unramified Crys  A zl W 5886923879f7: P2 M Global Theory Unramified Crys  A zl W 5886923879f7
-- statement:
--   The P2 M Global Theory Unramified Crys  A zl W 5886923879f7 construction uses the P2 M Global Theory Unramified Crys  A zl W 5886923879f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L399-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L399-L403

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
open scoped Formalism.Per

theorem P2M_GlobalTheory_UnramifiedCrys__A_zlW_5886923879f7 (T : LocTied l P AI) (z : ℤ_[l]) :
    AI.ιA (zlW l (OCb l) z) = algebraMap ℚ_[l] P.R.B (z : ℚ_[l]) := by sorry

alias «GlobalTheory».«UnramifiedCrys».«ιA_zlW» := P2M_GlobalTheory_UnramifiedCrys__A_zlW_5886923879f7
