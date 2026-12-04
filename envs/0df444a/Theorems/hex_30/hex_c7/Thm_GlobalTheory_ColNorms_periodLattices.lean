-- Prove2me | Theorems.hex_30.hex_c7.Thm_GlobalTheory_ColNorms_periodLattices
-- name    : GlobalTheory.ColNorms.periodLattices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:36.708544+00:00
-- url     : https://prove2.me/theorems/30c72ad2-a2a5-5916-bdd5-ce09806ad798
-- title:
--   Col Norms: period Lattices
-- statement:
--   The Col Norms construction uses the period Lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyPeriodLatticePropertiesHold.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyPeriodLatticePropertiesHold.lean#L13-L17

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_6c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyPeriodLatticePropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker

theorem GlobalTheory.ColNorms.periodLattices : PeriodLattices := by sorry
