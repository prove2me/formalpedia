-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.fg_inf_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:03:01.651746+00:00
-- url     : https://prove2.me/submissions/7083a2e4-cd2d-4628-bc52-885c72ef4ce0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_d1.hex_41.Thm_PositivityTheory_HtPt_Rc_fg_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {V Y : Type} [AddCommGroup V] [Module R V]
    (A : Submodule R V) (hA : A.FG) (φ : V →ₗ[R] (Y → C)) (B : Submodule R (Y → C)) (hB : B.FG) :
    (A ⊓ B.comap φ).FG := by
  classical
  haveI : Module.Finite R A := Module.Finite.iff_fg.mpr hA
  haveI : Module.Finite R B := Module.Finite.iff_fg.mpr hB
  let ψ : (A × B) →ₗ[R] (Y → C) :=
    φ.comp (A.subtype.comp (LinearMap.fst R A B)) - B.subtype.comp (LinearMap.snd R A B)
  have hk := fg_ker hv ψ
  have heq : A ⊓ B.comap φ = (LinearMap.ker ψ).map (A.subtype.comp (LinearMap.fst R A B)) := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨(⟨x, hxA⟩, ⟨φ x, hxB⟩), ?_, rfl⟩
      simp [ψ]
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      have h' : φ a = b := by simpa [ψ, sub_eq_zero] using hab
      refine ⟨a.2, ?_⟩
      show φ a ∈ B
      rw [h']
      exact b.2
  rw [heq]
  exact hk.map _
end PositivityTheory.HtPt.Rc
