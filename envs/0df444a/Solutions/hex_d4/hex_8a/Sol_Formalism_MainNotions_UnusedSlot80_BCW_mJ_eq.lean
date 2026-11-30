-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.mJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:19.914803+00:00
-- url     : https://prove2.me/submissions/4af14edb-b48f-446f-9f53-2e7461bf3dda

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_10.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_BCW_mJ_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (ρ : Representation LL G V) (g : G) (v : V) (x : V ⊗[Qp] B)
    (h : v ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) :
    ((1 : LL') ⊗ₜ[LL] v) ⊗ₜ[Qp] (1 : B) =
      actVB PD (bρ LL' ρ) g (mJ (LL := LL) (B := B) LL' x) - mJ (LL := LL) (B := B) LL' x := by
  have h1 := congrArg (mJ (LL := LL) (B := B) LL') h
  rw [map_sub, mJ_act] at h1
  exact h1
end Formalism.MainNotions.UnusedSlot80.BCW
