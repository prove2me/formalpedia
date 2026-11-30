-- Prove2me | Theorems.hex_06.hex_83.Thm_P2M_GlobalTheory_CrisPerFix_iterate__B_mul_c7b49e01958b
-- name    : P2M_GlobalTheory_CrisPerFix_iterate__B_mul_c7b49e01958b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:39:44.39023+00:00
-- url     : https://prove2.me/theorems/0683b9ac-b788-5249-9332-90e8455cf67a
-- title:
--   P2 M Global Theory Cris Per Fix iterate  B mul c7b49e01958b: P2 M Global Theory Cris Per Fix iterate  B mul c7b49e01958b
-- statement:
--   The P2 M Global Theory Cris Per Fix iterate  B mul c7b49e01958b construction uses the P2 M Global Theory Cris Per Fix iterate  B mul c7b49e01958b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemUnramifiedOfFrobeniusIterateFixedFil.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemUnramifiedOfFrobeniusIterateFixedFil.lean#L52-L59

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.CrisPerFix
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisPerFix_iterate__B_mul_c7b49e01958b (P : LocPrime l) (K : FinExt l) (j : ℕ) (b : ↥(K0 K)) (x : P.R.B) :
    (⇑P.φB)^[j] (algebraMap ↥(K0 K) P.R.B b * x) =
      algebraMap ↥(K0 K) P.R.B ((maxUnramifiedFrobenius P K ^ j) b) * (⇑P.φB)^[j] x := by sorry

alias «GlobalTheory».«CrisPerFix».«iterate_φB_mul» := P2M_GlobalTheory_CrisPerFix_iterate__B_mul_c7b49e01958b
