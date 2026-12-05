-- Prove2me | Theorems.hex_31.hex_f5.Thm_GlobalTheory_CovRep_isInducing_coe
-- name    : GlobalTheory.CovRep.isInducing_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:04:13.9903+00:00
-- url     : https://prove2.me/theorems/31f53d33-b90c-59ee-91d2-5b8625d13602
-- title:
--   Cov Rep: is Inducing coe
-- statement:
--   The Cov Rep construction uses the is Inducing coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L17-L17

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovRep
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CovRep.isInducing_coe : Topology.IsInducing (fun x : ℤ_[l] => (x : ℚ_[l])) := by sorry
