-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_prepare_tagged_basis
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:15:43.603488+00:00
-- url     : https://prove2.me/submissions/690cb0a1-795e-4463-b641-5992dfd0e493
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
import Theorems.hex_5b.hex_a7.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_overlap
import Theorems.hex_5b.hex_1c.Thm_QuantumLTF_Membership_Supplement_qht_tagged_sample_norm_bound

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Thm49Primitives Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let input := 
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            ‖act P.unitary input - tagged‖ ≤ δ / 2 ∧
            ∀ z : Qubits (q+(q+a)), z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k →
              act P.unitary input z = 0 := by
  obtain ⟨Cg, Cs, hCg, hCs, hprep⟩ := qht_prepare_tagged_overlap
  obtain ⟨Cn,hCn,hnorm⟩ := qht_tagged_sample_norm_bound
  refine ⟨max Cg Cn, Cs, hCg.trans_le (le_max_left _ _),hCs,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  have grid {G : ℝ} (hG : G ≤ max Cg Cn) :
      G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)) hgrid
  obtain ⟨a₀,ha₀⟩ := hprep D q hD hDq δ hδ hδ' hlog (grid (le_max_left _ _))
  refine ⟨a₀,?_⟩
  intro a ha
  obtain ⟨P,hP,hcorrect⟩ := ha₀ a ha
  refine ⟨P,hP,?_⟩
  intro k input tagged
  obtain ⟨hoverlap,hsupp⟩ := hcorrect k
  refine ⟨?_,hsupp⟩
  let ψ := act P.unitary input
  have hin : ‖input‖ = 1 := by
    let r := Fin.append (natToBits q k) (fun _ : Fin (q+a) => false)
    change ‖ket r‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r]
    · simp [ket, PiLp.single_apply]
    · intro z _ hz
      simp [ket, PiLp.single_apply, hz, Ne.symm hz]
    · simp
  have hp : ‖ψ‖ = 1 := by
    change ‖act P.unitary input‖ = 1
    rw [act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup P), hin]
  have hnorm' : ‖tagged‖^2 ≤ 1+δ^2/16 :=
    hnorm D q hD hDq δ hδ hδ' hlog (grid (le_max_right _ _)) a k
  have hi : 1-δ^2/16 ≤ (inner ℂ tagged ψ).re := hoverlap
  have hsq := @norm_sub_mul_self ℂ _ _ _ _ tagged ψ
  rw [hp] at hsq
  change ‖tagged-ψ‖ * ‖tagged-ψ‖ =
    ‖tagged‖ * ‖tagged‖ - 2 * (inner ℂ tagged ψ).re + 1 * 1 at hsq
  have hb : ‖tagged-ψ‖^2 ≤ (δ/2)^2 := by
    rw [pow_two, hsq]
    nlinarith only [hnorm', hi, sq_nonneg δ]
  change ‖ψ-tagged‖ ≤ δ/2
  rw [norm_sub_rev]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb
