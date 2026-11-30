-- Prove2me | solution 1 for Formalism.MainNotions.N.finite_DdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:47:33.468818+00:00
-- url     : https://prove2.me/submissions/907224b7-097d-43d6-a92e-b8bb4e048d5a

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_ed.hex_f0.Thm_Formalism_MainNotions_N_subsingleton_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL V]
namespace Formalism.MainNotions.N
theorem _root_.solution (h : IsDR PD ρ) : Module.Finite LL ↥(DdR PD ρ) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · haveI : Subsingleton (V ⊗[Qp] BdR) := subsingleton_tensor (V := V) BdR
    haveI : Subsingleton ↥(DdR PD ρ) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    first | exact inferInstance | exact Module.Finite.of_finite
  · haveI := PD.finK
    apply Module.finite_of_finrank_pos
    unfold IsDR at h
    rw [h]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
end Formalism.MainNotions.N
