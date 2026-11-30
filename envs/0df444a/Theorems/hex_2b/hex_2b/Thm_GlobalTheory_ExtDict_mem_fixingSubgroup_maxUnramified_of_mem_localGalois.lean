-- Prove2me | Theorems.hex_2b.hex_2b.Thm_GlobalTheory_ExtDict_mem_fixingSubgroup_maxUnramified_of_mem_localGalois
-- name    : GlobalTheory.ExtDict.mem_fixingSubgroup_maxUnramified_of_mem_localGalois
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:22:05.367241+00:00
-- url     : https://prove2.me/theorems/2b2b48ee-fa3c-4425-b6a0-154c1f8bd9b7
-- title:
--   Ext Dict: mem fixing Subgroup max Unramified of mem local Galois
-- statement:
--   The Ext Dict construction uses the mem fixing Subgroup max Unramified of mem local Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFixingSubgroupMaxUnramifiedOfMemLocalGalois.lean#L186-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFixingSubgroupMaxUnramifiedOfMemLocalGalois.lean#L186-L187

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.ExtDict.mem_fixingSubgroup_maxUnramified_of_mem_localGalois (K : FinExt l) {g : GQ l} (hg : g ∈ GK K) : g ∈ (K0 K).fixingSubgroup := by sorry
