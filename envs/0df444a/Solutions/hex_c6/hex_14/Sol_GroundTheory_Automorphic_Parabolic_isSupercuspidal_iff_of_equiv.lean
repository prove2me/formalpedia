-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:36:44.448248+00:00
-- url     : https://prove2.me/submissions/a2bda3e9-f4f8-484e-89a9-563abcb4baed

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Theorems.hex_08.hex_18.Thm_GroundTheory_Automorphic_Parabolic_IsSupercuspidal_of_equiv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_89.hex_80.Thm_GroundTheory_Automorphic_UnitaryRep_IsIrreducible_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin n) F) V} {π' : Representation ℂ (GL (Fin n) F) V'}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (e : π.Equiv π') : IsSupercuspidal π ↔ IsSupercuspidal π' :=
  ⟨fun h => h.of_equiv e, fun h => h.of_equiv e.symm⟩
end GroundTheory.Automorphic.Parabolic
