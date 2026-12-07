-- Prove2me | Theorems.hex_01.hex_6b.Thm_P2M_GlobalTheory_AinfK__A_iter_55373719a800
-- name    : P2M_GlobalTheory_AinfK__A_iter_55373719a800
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:32:47.000721+00:00
-- url     : https://prove2.me/theorems/016ba3b3-c96f-5611-9c17-ceb6c23cf057
-- title:
--   P2 M Global Theory Ainf K  A iter 55373719a800: P2 M Global Theory Ainf K  A iter 55373719a800
-- statement:
--   The P2 M Global Theory Ainf K  A iter 55373719a800 construction uses the P2 M Global Theory Ainf K  A iter 55373719a800 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L210-L213

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}

theorem P2M_GlobalTheory_AinfK__A_iter_55373719a800 (g : GQ l) (n : ℕ) (a : Ainf l) :
    Per.σA g ((⇑(Per.φA l))^[n] a) = (⇑(Per.φA l))^[n] (Per.σA g a) := by sorry

alias «GlobalTheory».«AinfK».«σA_iter» := P2M_GlobalTheory_AinfK__A_iter_55373719a800
