-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.pi_span_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:16.391122+00:00
-- url     : https://prove2.me/submissions/126cc237-dba6-45d6-9fa8-1a7529f6d411

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv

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
theorem _root_.solution (c : C) (Y : Type) [Finite Y] :
    (Submodule.pi Set.univ fun _ : Y => (Submodule.span R {c} : Submodule R C)).FG := by
  classical
  let L : (Y → R) →ₗ[R] (Y → C) :=
    LinearMap.pi (fun y => (LinearMap.toSpanSingleton R C c).comp (LinearMap.proj y))
  have heq : Submodule.pi Set.univ (fun _ : Y => (Submodule.span R {c} : Submodule R C)) =
      LinearMap.range L := by
    ext f
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_span_singleton,
      LinearMap.mem_range]
    constructor
    · intro hf
      choose a ha using hf
      exact ⟨a, funext fun y => by simp [L, ha y]⟩
    · rintro ⟨a, rfl⟩ y
      exact ⟨a y, by simp [L]⟩
  rw [heq, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map L
end PositivityTheory.HtPt.Rc
