-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_proof_30eadb7adf9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:44.513154+00:00
-- url     : https://prove2.me/submissions/05d59708-d126-4c71-a632-db8d07fbf9bd

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
import Theorems.hex_f8.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_exists_slice_a10ef658a848
import Theorems.hex_46.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_fwdDiff_iter_eval_f5befa1ed1e0
import Theorems.hex_6e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_sum_subsets_eq_fwdDiff_54b346e9f7b5
import Theorems.hex_d8.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_tensorSub_const_219efe405c87
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_9b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrLen_primeOf_eq_finrank_19e1dbc5a26e
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open Filter
noncomputable section
universe u w
open VeryAmpleHilbert
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace VeryAmpleHilbert
theorem _root_.solution (hS : VeryAmpleSnapper.Statement.{u, w}) : VeryAmpleHilbert.Statement.{u, w} := by
  intro k _ Ω _ _ N x e Nb hZ hN
  obtain ⟨hfin, Q, c₀, hdeg, hQ, hQ0⟩ := hS k Ω N x e Nb hZ hN
  have hpow : ∀ n : ℕ, twistMul Nb.toSubSystem n 0 = Nb.toSubSystem.pow n := fun n =>
    SubSystem.twist_twistSys_zero _
  refine ⟨fun n => hpow n ▸ hfin n 0, ?_⟩
  obtain ⟨P, hPdeg, hPe, hPev⟩ := exists_slice Q e hdeg 0
  refine ⟨P, hPdeg, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hZ.relevant
    have hxj : x j ≠ 0 := fun h0 => hj ((mem_primeOf_of_isHomogeneous x
      (MvPolynomial.isHomogeneous_X k j)).mpr (by rw [MvPolynomial.aeval_X, h0]))
    have hsum : ∀ c : ℕ, c₀ ≤ c → (interSum (primeOf (S := k) x) (fun _ : Fin e => Nb.toSubSystem) c : ℚ) =
        e.factorial * Q.coeff (Finsupp.single 0 e) := by
      intro c hc
      obtain ⟨p, hpd, hpe, hpv⟩ := exists_slice Q e hdeg c
      rw [← hpe, ← fwdDiff_iter_eval p e hpd 0, funext hpv, ← sum_subsets_eq_fwdDiff, interSum]
      push_cast
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [tensorSub_const, SectionsOverLocalization.restrLen_primeOf_eq_finrank x hxj, Int.cast_natCast]
      congr 1
      have h := hQ T.card c hc
      rw [Int.cast_natCast] at h
      exact h
    set z := interSum (primeOf (S := k) x) (fun _ : Fin e => Nb.toSubSystem) c₀.toNat
    have hz : ∀ c : ℕ, c₀.toNat ≤ c →
        interSum (primeOf (S := k) x) (fun _ : Fin e => Nb.toSubSystem) c = z := fun c hc => by
      have h1 := hsum c (by omega)
      rw [← hsum c₀.toNat (by omega)] at h1
      exact_mod_cast h1
    have hlim : interNum (primeOf (S := k) x) (fun _ : Fin e => Nb.toSubSystem) = z :=
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨c₀.toNat, fun c hc => (hz c hc).symm⟩)).limUnder_eq
    rw [hlim, hsum c₀.toNat (by omega), hPe, mul_comm]
  · filter_upwards [hQ0] with n hn
    rw [hn, hPev]
end VeryAmpleHilbert
end GroundTheory.Heights₂.Heights.Kleiman
