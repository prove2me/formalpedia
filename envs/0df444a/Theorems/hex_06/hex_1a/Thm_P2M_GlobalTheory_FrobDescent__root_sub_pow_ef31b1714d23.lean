-- Prove2me | Theorems.hex_06.hex_1a.Thm_P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23
-- name    : P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:34:52.289817+00:00
-- url     : https://prove2.me/theorems/061a385d-8f7f-515a-9c62-d532cd40048b
-- title:
--   P2 M Global Theory Frob Descent  root sub pow ef31b1714d23: P2 M Global Theory Frob Descent  root sub pow ef31b1714d23
-- statement:
--   The P2 M Global Theory Frob Descent  root sub pow ef31b1714d23 construction uses the P2 M Global Theory Frob Descent  root sub pow ef31b1714d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L424-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L424-L425

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23 (j : ℕ) : (AI.εroot j - 1) ^ l ^ j = AI.ε - 1 := by sorry

alias «GlobalTheory».«FrobDescent».«εroot_sub_pow» := P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23
