-- Prove2me | Theorems.hex_26.hex_e9.Thm_GlobalTheory_LatRed_mk_surjective
-- name    : GlobalTheory.LatRed.mk_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:28:27.646264+00:00
-- url     : https://prove2.me/theorems/26e909c5-0520-44ee-9281-8a3b875408cc
-- title:
--   Lat Red: mk surjective
-- statement:
--   The Lat Red construction uses the mk surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeCocyclesFinitelyGeneratedModPrime.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeCocyclesFinitelyGeneratedModPrime.lean#L40-L40

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2LocalStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_09.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCocyclesFinitelyGeneratedModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.LatRed
variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]
variable (T : Submodule O V) (ϖ : O)
variable {T ϖ}

theorem GlobalTheory.LatRed.mk_surjective : Function.Surjective (mk T ϖ) := by sorry
