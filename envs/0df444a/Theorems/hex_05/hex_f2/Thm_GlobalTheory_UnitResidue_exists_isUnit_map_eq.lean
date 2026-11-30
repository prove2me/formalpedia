-- Prove2me | Theorems.hex_05.hex_f2.Thm_GlobalTheory_UnitResidue_exists_isUnit_map_eq
-- name    : GlobalTheory.UnitResidue.exists_isUnit_map_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:17:41.441125+00:00
-- url     : https://prove2.me/theorems/05f2835c-39c9-5e06-8992-148964ba8ba9
-- title:
--   Unit Residue: exists is Unit map eq
-- statement:
--   The Unit Residue construction uses the exists is Unit map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L12-L31

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue

theorem GlobalTheory.UnitResidue.exists_isUnit_map_eq {A B : Type} [CommRing A] [CommRing B] [IsArtinianRing A] (φ : A →+* B) (a : A)
    (ha : IsUnit (φ a)) : ∃ b b' : A, b * b' = 1 ∧ φ b = φ a := by sorry
