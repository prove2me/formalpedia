-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.inf_addFun_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:07:17.190582+00:00
-- url     : https://prove2.me/submissions/2446b25f-7801-4caa-91ee-4c7e294024ca

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_1f.hex_38.Thm_PositivityTheory_HtPt_Rc_fg_of_iff
import Theorems.hex_f5.hex_64.Thm_PositivityTheory_HtPt_Rc_fg_inf_comap
import Theorems.hex_da.hex_8b.Thm_PositivityTheory_HtPt_Rc_pi_span_fg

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
theorem _root_.solution (hv : v.Integers R) (p : ℕ) {N : Type} [AddCommGroup N] [Finite N]
    (A : Submodule R (N → C)) (hA : A.FG) : (A ⊓ addFun R p N).FG := by
  classical
  let φ : (N → C) →ₗ[R] (N × N → C) :=
    LinearMap.funLeft R C (fun q : N × N => q.1 + q.2) - LinearMap.funLeft R C Prod.fst -
      LinearMap.funLeft R C Prod.snd
  refine fg_of_iff (fg_inf_comap hv A hA φ _ (pi_span_fg (R := R) ((p : ℕ) : C) (N × N)))
    (fun f => ?_)
  rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_pi]
  refine and_congr_right fun _ => ⟨fun h q _ => h q.1 q.2, fun h => ?_⟩
  show ∀ x y : N, f (x + y) - f x - f y ∈ pInt R p
  exact fun x y => h (x, y) (Set.mem_univ _)
end PositivityTheory.HtPt.Rc
