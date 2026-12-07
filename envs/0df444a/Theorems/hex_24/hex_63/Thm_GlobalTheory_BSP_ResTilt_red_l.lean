-- Prove2me | Theorems.hex_24.hex_63.Thm_GlobalTheory_BSP_ResTilt_red_l
-- name    : GlobalTheory.BSP.ResTilt.red_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:01.540147+00:00
-- url     : https://prove2.me/theorems/24638811-6964-56f8-9ddd-514be3b1126a
-- title:
--   Res Tilt: red l
-- statement:
--   The Res Tilt construction uses the red l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsResidueTiltInjectiveRetract.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsResidueTiltInjectiveRetract.lean#L21-L22

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_9a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueTiltInjectiveRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.ResTilt
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ) [NeZero a]

theorem GlobalTheory.BSP.ResTilt.red_l : red l a (l : (Wq l a)⟦X⟧) = 0 := by sorry
