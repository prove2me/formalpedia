-- Prove2me | Theorems.hex_29.hex_49.Thm_GroundTheory_Automorphic_UnitaryAdmissible_nontrivial_of_isIrreducible
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.nontrivial_of_isIrreducible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:43.186138+00:00
-- url     : https://prove2.me/theorems/2949064c-229c-55cb-b4aa-8e89f62f573b
-- title:
--   Unitary Admissible: nontrivial of is Irreducible
-- statement:
--   The Unitary Admissible construction uses the nontrivial of is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/FiltrationCocycleLiftCriterion.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/FiltrationCocycleLiftCriterion.lean#L29-L36

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Definitions.hex_26.hex_9d.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_KTypeExist
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_b1.hex_c6.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_FiltrationCocycleLiftCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Module
variable {K : Type*} [Monoid K] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ K W} {ρ : Representation ℂ K V}

theorem GroundTheory.Automorphic.UnitaryAdmissible.nontrivial_of_isIrreducible [τ.IsIrreducible] : Nontrivial W := by sorry
