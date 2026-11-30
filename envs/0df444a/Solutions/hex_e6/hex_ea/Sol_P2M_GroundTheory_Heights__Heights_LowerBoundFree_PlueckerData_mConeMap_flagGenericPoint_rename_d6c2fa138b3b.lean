-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_flagGenericPoint_rename_d6c2fa138b3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:29.511663+00:00
-- url     : https://prove2.me/submissions/e4437663-91c7-4aa3-8014-e95ae78e439f

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
import Theorems.hex_a1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of_Hom_apply_493914ee1935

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
variable {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
variable {H : HodgeData D} (B : AdaptedBasis H)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
theorem _root_.solution (f : MRing ι) :
    mConeMap (Pl.flagGenericPoint B) (rename Pl.xV f) =
      rename (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))) (MvPolynomial.map Pl.ofΩHom (mConeMap D.y f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mConeMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    simp only [map_mul, hp, rename_X]
    congr 1
    simp [mConeMap, xV, flagGenericPoint, ofΩHom_apply]
end GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
