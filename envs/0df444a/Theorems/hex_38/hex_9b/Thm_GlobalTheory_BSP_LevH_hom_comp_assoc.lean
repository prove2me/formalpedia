-- Prove2me | Theorems.hex_38.hex_9b.Thm_GlobalTheory_BSP_LevH_hom_comp_assoc
-- name    : GlobalTheory.BSP.LevH.hom_comp_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:42:37.110811+00:00
-- url     : https://prove2.me/theorems/389b4c6a-3784-5679-bafc-dfeff8730ba8
-- title:
--   Lev H: hom comp assoc
-- statement:
--   The Lev H construction uses the hom comp assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedPhiModuleDescentFiniteLevel.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedPhiModuleDescentFiniteLevel.lean#L55-L56

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescentFreeModuleCocycleStatement
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_5b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedPhiModuleDescentFiniteLevel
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LevH
open CategoryTheory
variable {l : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.BSP.LevH.hom_comp_assoc {B C D E : Obj l R} (h : Hom D E) (g : Hom C D) (f : Hom B C) :
    (h.comp g).comp f = h.comp (g.comp f) := by sorry
