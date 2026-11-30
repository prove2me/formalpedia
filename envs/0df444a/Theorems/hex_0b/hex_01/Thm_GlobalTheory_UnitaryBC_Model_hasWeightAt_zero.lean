-- Prove2me | Theorems.hex_0b.hex_01.Thm_GlobalTheory_UnitaryBC_Model_hasWeightAt_zero
-- name    : GlobalTheory.UnitaryBC.Model.hasWeightAt_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:11.314073+00:00
-- url     : https://prove2.me/theorems/0b01ac11-0bc1-5dce-88f5-e1144ae9c2e8
-- title:
--   Model: has Weight At zero
-- statement:
--   The Model construction uses the has Weight At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L183-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L183-L210

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.Model.hasWeightAt_zero (τ : E →+* ℂ) : HasWeightAt (constU E 1) τ (zeroWt 1) := by sorry
