-- Prove2me | Theorems.hex_0c.hex_a6.Thm_P2M_GlobalTheory_BSP_HomDefect_map_smul__0e0d3eca85e1
-- name    : P2M_GlobalTheory_BSP_HomDefect_map_smul__0e0d3eca85e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:45:36.303404+00:00
-- url     : https://prove2.me/theorems/0ca6631a-306d-500a-b594-4d6cf5911e59
-- title:
--   P2 M Global Theory BSP Hom Defect map smul  0e0d3eca85e1: P2 M Global Theory BSP Hom Defect map smul  0e0d3eca85e1
-- statement:
--   The P2 M Global Theory BSP Hom Defect map smul  0e0d3eca85e1 construction uses the P2 M Global Theory BSP Hom Defect map smul  0e0d3eca85e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomDefectFrobeniusEquation.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomDefectFrobeniusEquation.lean#L17-L19

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
import Definitions.hex_3e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomDefectFrobeniusEquation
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HomDefect

theorem P2M_GlobalTheory_BSP_HomDefect_map_smul__0e0d3eca85e1 {R R' : Type} [CommRing R] [CommRing R'] {m n : Type} (φ : R →+* R') (c : R)
    (M : Matrix m n R) : (c • M).map φ = φ c • M.map φ := by sorry

alias «GlobalTheory».«BSP».«HomDefect».«map_smul'» := P2M_GlobalTheory_BSP_HomDefect_map_smul__0e0d3eca85e1
