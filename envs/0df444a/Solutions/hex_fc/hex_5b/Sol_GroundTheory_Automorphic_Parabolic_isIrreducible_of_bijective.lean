-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isIrreducible_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:51.560172+00:00
-- url     : https://prove2.me/submissions/c0449d4a-6936-4079-899d-d2932a19a717

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {G : Type*} [Group G] {V U : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V}
    {ρ' : Representation ℂ G U} (e : Representation.IntertwiningMap ρ ρ')
    (he : Function.Bijective e) [ρ'.IsIrreducible] : ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have : IsSimpleModule (MonoidAlgebra ℂ G) ρ'.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ').1 inferInstance
  exact IsSimpleModule.congr (LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ' e) he)
end GroundTheory.Automorphic.Parabolic
