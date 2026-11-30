-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.BorderedDeterminants.lowerNZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:19:41.361562+00:00
-- url     : https://prove2.me/submissions/27fcf419-06b1-4639-858c-d1236abf33b2

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Theorems.hex_ae.hex_02.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_subRel
import Theorems.hex_f5.hex_c8.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_borderFirst
import Theorems.hex_ae.hex_1f.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_sumBorder
import Theorems.hex_2c.hex_ce.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_sumBorder_zero
import Theorems.hex_58.hex_75.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_cpol_self
import Theorems.hex_90.hex_5b.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_erase_zero
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BorderedDeterminants
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
namespace Formalism.FourierDecayAlt.P.BorderedDeterminants
theorem _root_.solution (hD : VecDown) : LowerNZ := by
  intro V _ _ n E l hE hq m hm hne i hi hbot
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hgl, -, hvec, -, hyc, -⟩ := subRel (Module.End ℂ V) n E hE
  obtain ⟨Φ, h1, h2, h3⟩ := hD V n (subA E) (yK E) hgl hvec hyc m hm v hv
  have hΦ : ∀ x, Φ i x = 0 := by
    intro x
    have hx := h2 i x
    rw [hbot] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  have hmem : ∀ w, qdet (subA E) w v = cpol m w • v := by
    intro w
    have hv' : v ∈ ⨅ w : ℂ, LinearMap.ker (qdet (subA E) w - cpol m w • (1 : Module.End ℂ V)) := hv
    have hw := (Submodule.mem_iInf _).mp hv' w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hw
    simpa using hw
  have hB := borderFirst (Module.End ℂ V) n E hE (1 - m i)
  have h3' : ∀ i' x : Fin n, ∑ a : Fin n, ((-1 : ℂ) ^ ((a : ℕ) + (x : ℕ))) •
      qminor (subA E) (skip1 x) (skip1 a) (1 - m i - 2) (Φ i' a) =
      (∏ j ∈ Finset.univ.erase i', (-m i + m j)) • Φ i' x := by
    intro i' x
    have e := h3 i' x (-m i)
    have e2 : (-m i - 1 : ℂ) = 1 - m i - 2 := by ring
    rw [e2] at e
    rw [← e]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.add_comm]
  have hswap : (∑ w : Fin n, ∑ x : Fin n, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : Module.End ℂ V) *
        (etaK E w * qminor (subA E) (skip1 w) (skip1 x) (1 - m i - 2) * yK E x)) =
      ∑ w : Fin n, ∑ x : Fin n, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : Module.End ℂ V) *
        (etaK E x * qminor (subA E) (skip1 x) (skip1 w) (1 - m i - 2) * yK E w) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
    rw [Nat.add_comm]
  have hsum := sumBorder (etaK E) (yK E) (fun w x => qminor (subA E) (skip1 x) (skip1 w) (1 - m i - 2)) Φ
    (fun i' => ∏ j ∈ Finset.univ.erase i', (-m i + m j)) v h1 h3'
  have hz := sumBorder_zero (etaK E) Φ (fun i' => ∏ j ∈ Finset.univ.erase i', (-m i + m j)) i hΦ
    (fun i' hi' => erase_zero m i i' hi')
  have hq' := hq (1 - m i) v
  rw [hB, LinearMap.sub_apply, hswap, hsum, hz, sub_zero, Module.End.mul_apply] at hq'
  have e3 : (1 - m i - 1 : ℂ) = -m i := by ring
  rw [e3, hmem, cpol_self, zero_smul, map_zero] at hq'
  have hcl : cpol l (1 - m i) = 0 := by
    rcases smul_eq_zero.mp hq'.symm with h | h
    · exact h
    · exact absurd h hv0
  unfold cpol at hcl
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hcl
  exact hi j (by linear_combination -hj)
end Formalism.FourierDecayAlt.P.BorderedDeterminants
