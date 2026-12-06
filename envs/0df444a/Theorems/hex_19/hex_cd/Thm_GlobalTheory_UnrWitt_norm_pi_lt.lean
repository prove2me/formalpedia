-- Prove2me | Theorems.hex_19.hex_cd.Thm_GlobalTheory_UnrWitt_norm_pi_lt
-- name    : GlobalTheory.UnrWitt.norm_pi_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:34.936588+00:00
-- url     : https://prove2.me/theorems/19cd4622-9761-510e-8042-10c74f2e917e
-- title:
--   Unr Witt: norm pi lt
-- statement:
--   The Unr Witt construction uses the norm pi lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowMulEqThetaWitt.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowMulEqThetaWitt.lean#L36-L71

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_78.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowMulEqThetaWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.UnrWitt
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.UnrWitt.norm_pi_lt {K : FinExt l} (bk : BK K) : ‖((Per.θ l (bk.ev X) : OC l) : ℂ_[l])‖ < 1 := by sorry
