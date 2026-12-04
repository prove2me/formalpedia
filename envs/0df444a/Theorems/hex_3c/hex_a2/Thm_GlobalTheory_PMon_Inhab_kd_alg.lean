-- Prove2me | Theorems.hex_3c.hex_a2.Thm_GlobalTheory_PMon_Inhab_kd_alg
-- name    : GlobalTheory.PMon.Inhab.kd_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:54.110487+00:00
-- url     : https://prove2.me/theorems/3ca2573b-c537-5bac-a71b-4199e060d402
-- title:
--   Inhab: kd alg
-- statement:
--   The Inhab construction uses the kd alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAdmissibleSemistable.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAdmissibleSemistable.lean#L36-L37

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Inhab
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.PMon.Inhab.kd_alg (q : ℚ_[l]) : kd P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) q) = algebraMap ℚ_[l] P.R.BdR q := by sorry
