-- Prove2me | solution 1 for GlobalTheory.OccRowVec.finRep_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:32.820478+00:00
-- url     : https://prove2.me/submissions/1cb65804-355b-4243-b9b9-afce00cf8ffd

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFixedVectorOfTypeOccurringInRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory GlobalTheory.OccRowVec
open Representation
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.OccRowVec
theorem _root_.solution (π : Formalism.L2.NG.FinTyp L n) :
    ∀ W : Submodule ℂ π.S, (∀ g, ∀ x ∈ W, finRep π g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  have hst : ∀ h, ∀ f ∈ W.map π.S.subtype, Formalism.L2.NG.rt L n h f ∈ W.map π.S.subtype := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨finRep π g x, hW g x hx, rfl⟩
  rcases π.irr (W.map π.S.subtype) (Submodule.map_subtype_le _ _) hst with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : (x : Formalism.AUTREP.GAf L n → ℂ) ∈ W.map π.S.subtype := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  · right
    rw [eq_top_iff]
    intro x _
    have : (x : Formalism.AUTREP.GAf L n → ℂ) ∈ W.map π.S.subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hxy⟩ := this
    have : y = x := Subtype.ext hxy
    subst this
    exact hy
end GlobalTheory.OccRowVec
