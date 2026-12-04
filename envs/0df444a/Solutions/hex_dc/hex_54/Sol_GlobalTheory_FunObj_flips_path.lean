-- Prove2me | solution 1 for GlobalTheory.FunObj.flips_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:36:48.495651+00:00
-- url     : https://prove2.me/submissions/e470471d-ce82-4e56-b5f4-dd6658a9678e

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] borelKw
attribute [local instance] borelSpaceKw
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)
variable {G} (B : Frames G)
namespace GlobalTheory.FunObj
theorem _root_.solution {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] {Γ : Grid k} (s : Assignment) (ψ : AddChar k Circle) (ϖ : kˣ) (e : ℕ)
    (l : List (ℕ × ℕ)) (S : Γ.PiLocalization₂) : (S.flips s ψ ϖ e l).path = l.foldl (fun γ x => flipPath x.1 x.2 γ) S.path := by
  induction l generalizing S with
  | nil => rfl
  | cons x l ih => exact ih (S.flip s ψ ϖ e x)
end GlobalTheory.FunObj
