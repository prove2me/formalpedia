-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.clean_qht_tagged_synthesis_and_erasure
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:04:48.628535+00:00
-- url     : https://prove2.me/submissions/464b72e0-38d9-4e25-89d2-4e7bffa22ec1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_43.hex_4d.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_clean
import Theorems.hex_bd.hex_d7.Thm_QuantumLTF_Membership_Supplement_qht_tag_degree_clean
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives Matrix
set_option autoImplicit false

private lemma reverse_adjoint {L : ℕ} (C : Circuit gates12 L) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons g c ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,circuit_unitary_cons,star_mul,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]
theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (P Q : Circuit gates12 (q+(q+a))),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          (Q.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            let input := ∑ k : Fin D, c k •
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act P.unitary input - tagged‖ ≤ δ/2 ∧
            ‖act Q.unitary tagged - erased‖ ≤ δ/2 := by
  obtain ⟨Gp, Sp, hGp, hSp, hprep⟩ := qht_prepare_tagged_clean
  obtain ⟨Gw, Sw, hGw, hSw, htag⟩ := qht_tag_degree_clean
  refine ⟨max Gp Gw, max Sp Sw, hGp.trans_le (le_max_left _ _),
    hSp.trans_le (le_max_left _ _), ?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  have grid {G : ℝ} (hG : G ≤ max Gp Gw) :
      G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)) hgrid
  have hlq : 0 ≤ Real.log ((2:ℝ)^q) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hlδ : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  have size {S sz : ℝ} (hS : S ≤ max Sp Sw)
      (hs : sz ≤ S*Real.log ((2:ℝ)^q)^3*Real.log (1/δ)) :
      sz ≤ max Sp Sw*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) :=
    hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS (pow_nonneg hlq 3)) hlδ)
  obtain ⟨ap, hp⟩ := hprep D q hD hDq δ hδ hδ' hlog (grid (le_max_left _ _))
  obtain ⟨aw, hw⟩ := htag D q hD hDq δ hδ hδ' hlog (grid (le_max_right _ _))
  let a := max ap aw
  obtain ⟨P, hPsize, hP⟩ := hp a (le_max_left _ _)
  obtain ⟨W, hWsize, hW⟩ := hw a (le_max_right _ _)
  let Q : Circuit gates12 (q+(q+a)) := W.reverse.map Thm49Primitives.GateApp.adj
  have hQsize : Q.size = W.size := by simp [Q, Circuit.size]
  have hQW : Q.unitary * W.unitary = 1 := by
    rw [show Q.unitary = star W.unitary from reverse_adjoint W]
    exact Matrix.mem_unitaryGroup_iff'.mp (circuit_unitary_mem_unitaryGroup W)
  refine ⟨a, P, Q, size (le_max_left _ _) hPsize,
    ?_, ?_⟩
  · rw [hQsize]
    exact size (le_max_right _ _) hWsize
  · intro c hc input tagged erased
    refine ⟨hP c hc, ?_⟩
    have hforward : ‖act W.unitary erased - tagged‖ ≤ δ / 2 := hW c hc
    have hact : act Q.unitary (act W.unitary erased) = erased := by
      rw [← act_mul, hQW, act_one]
    rw [← hact, ← act_sub, act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup Q),
      norm_sub_rev]
    exact hforward
