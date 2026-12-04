-- Prove2me | Theorems.hex_43.hex_e7.Thm_GroundTheory_ProfCoh_exists_levelTransition_eq_zero
-- name    : GroundTheory.ProfCoh.exists_levelTransition_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:37.211804+00:00
-- url     : https://prove2.me/theorems/43e79a90-8a15-5d20-b0ec-2ee20f9b92bc
-- title:
--   Prof Coh: exists level Transition eq zero
-- statement:
--   The Prof Coh construction uses the exists level Transition eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L123-L145

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
variable {K}
set_option maxHeartbeats 1600000

theorem GroundTheory.ProfCoh.exists_levelTransition_eq_zero (n : ℕ) (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n)
    (hy : (levelInfl K p.1 n).hom y = 0) :
    ∃ (q : GLevel K) (h : p ≤ q),
      (HomologicalComplex.homologyMap (levelCochainsMap h) n).hom y = 0 := by sorry
