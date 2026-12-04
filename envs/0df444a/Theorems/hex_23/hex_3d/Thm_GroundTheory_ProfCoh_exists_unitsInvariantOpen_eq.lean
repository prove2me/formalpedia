-- Prove2me | Theorems.hex_23.hex_3d.Thm_GroundTheory_ProfCoh_exists_unitsInvariantOpen_eq
-- name    : GroundTheory.ProfCoh.exists_unitsInvariantOpen_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:22.524038+00:00
-- url     : https://prove2.me/theorems/233daca3-588c-5e36-8986-1b1348784cab
-- title:
--   Prof Coh: exists units Invariant Open eq
-- statement:
--   The Prof Coh construction uses the exists units Invariant Open eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L123-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L123-L133

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [IsSepClosure K Ksep]

theorem GroundTheory.ProfCoh.exists_unitsInvariantOpen_eq (W : Subgroup Gal(Ksep/K))
    (v : (Rep.res W.subtype (galUnits.{0} K Ksep)).ρ.invariants) :
    ∃ a : (fixedField W)ˣ, unitsInvariantOpen W a = v := by sorry
