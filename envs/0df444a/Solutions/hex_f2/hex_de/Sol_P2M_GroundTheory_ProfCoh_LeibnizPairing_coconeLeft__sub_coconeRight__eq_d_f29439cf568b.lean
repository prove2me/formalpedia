-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:15:39.104645+00:00
-- url     : https://prove2.me/submissions/a6dc82cf-79f8-4318-98df-036b8b7898ef

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
import Theorems.hex_cc.hex_f9.Thm_GroundTheory_ProfCoh_LeibnizPairing_shiftLeft_sub_shiftRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {LA LB LC : CochainComplex (ModuleCat.{u} k) ℕ} (μLL : LeibnizPairing LA LB LC)
variable {KA KB KC LA' LB' : CochainComplex (ModuleCat.{u} k) ℕ} {fA : KA ⟶ LA} {fB : KB ⟶ LB}
  (ρA : KA ⟶ LA') (ρB : KB ⟶ LB') (μL : LeibnizPairing LA LB' LC) (μR : LeibnizPairing LA' LB LC)
  (hLL : ∀ {r s n : ℕ} (h : r + s = n) (u : LA.X r) (y : KB.X s),
    μL.μ h u ((ρB.f s).hom y) = μLL.μ h u ((fB.f s).hom y))
  (hRR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (w : LB.X s),
    μR.μ h ((ρA.f r).hom x) w = μLL.μ h ((fA.f r).hom x) w)
variable {fC : KC ⟶ LC} (μK : LeibnizPairing KA KB KC)
  (hL : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μL.μ h ((fA.f r).hom x) ((ρB.f s).hom y))
  (hR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μR.μ h ((ρA.f r).hom x) ((fB.f s).hom y))
include hLL hRR
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s m : ℕ} (h : r + s = m + 1)
    (X : (mappingCoconeNat fA).X r) (Y : (mappingCoconeNat fB).X s)
    (hX : (mappingCoconeNatD fA r).hom X = 0) (hY : (mappingCoconeNatD fB s).hom Y = 0) :
    ∃ W : (mappingCoconeNat fC).X m,
      coconeLeftμ μL ρB μK (f := fA) (f' := fC) h X (((mappingCoconeNat.fst fB).f s).hom Y) -
        coconeRightμ μR ρA μK (f := fB) (f' := fC) h (((mappingCoconeNat.fst fA).f r).hom X) Y =
      (mappingCoconeNatD fC m).hom W := by
  obtain ⟨x0, b⟩ := X
  obtain ⟨y0, c⟩ := Y
  refine ⟨((0 : KC.X m), (-1 : k) ^ r • μLL.shiftBoth r s m h b c), Prod.ext ?_ ?_⟩
  · change μK.μ h x0 y0 - μK.μ h x0 y0 = (KC.d m (m + 1)).hom 0
    rw [sub_self, map_zero]
  · change μL.shiftLeft r s (m + 1) h b ((ρB.f s).hom y0) -
        (-1 : k) ^ r • μR.shiftRight r s (m + 1) h ((ρA.f r).hom x0) c =
      shiftNegOneSucc LC m ((fC.f m).hom 0) +
        (shiftNegOneD LC m).hom ((-1 : k) ^ r • μLL.shiftBoth r s m h b c)
    rw [map_zero, map_zero, zero_add]
    exact shiftLeft_sub_shiftRight μLL ρA ρB μL μR hLL hRR h x0 b y0 c (congrArg Prod.snd hX)
      (congrArg Prod.snd hY)
end GroundTheory.ProfCoh.LeibnizPairing
