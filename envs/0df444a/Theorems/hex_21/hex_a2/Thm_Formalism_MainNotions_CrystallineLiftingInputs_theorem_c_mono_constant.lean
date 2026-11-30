-- Prove2me | Theorems.hex_21.hex_a2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_theorem_c_mono_constant
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.theorem_c_mono_constant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:04:50.57986+00:00
-- url     : https://prove2.me/theorems/21a2c666-5289-53a6-b8d6-26ecd801e2eb
-- title:
--   Crystalline Lifting Inputs: theorem c mono constant
-- statement:
--   The Crystalline Lifting Inputs construction uses the theorem c mono constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingInputs.lean#L395-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingInputs.lean#L395-L412

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_a7.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrCohomologyExtensions
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct

theorem Formalism.MainNotions.CrystallineLiftingInputs.theorem_c_mono_constant (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) {C C' : ℝ} (hC : C ≤ C') (h : aux₃ D HW F C) : aux₃ D HW F C' := by sorry
