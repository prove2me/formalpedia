-- Prove2me | Theorems.hex_24.hex_c1.Thm_GlobalTheory_CovRep_zOm_smul_eq
-- name    : GlobalTheory.CovRep.zOm_smul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:01.590743+00:00
-- url     : https://prove2.me/theorems/24c1c180-d0ce-5e4d-923f-54b995b4c9cb
-- title:
--   Cov Rep: z Om smul eq
-- statement:
--   The Cov Rep construction uses the z Om smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L12-L15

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

theorem GlobalTheory.CovRep.zOm_smul_eq {m a : ℕ} (c : ℤ_[l]) (x : Fin m → Matrix (Fin a) (Fin a) (Om l)) :
    zOm l c • x = ((c : ℚ_[l])) • x := by sorry
