-- Prove2me | solution 1 for ssc_d1_packet_counter_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:49.426538+00:00
-- url     : https://prove2.me/submissions/477f8a71-6254-438d-96cb-a3d4672ab34d

import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Theorems.hex_82.hex_23.Thm_ssc_d1_packet_choice_sum


theorem solution {R : Type} [CommSemiring R] {m : ℕ} (rows : List (R × (Fin m→R))) (target : Fin m→ℕ) :
    (Finset.range (2^(Ssc.D1.choiceBits rows.length m))).sum (Ssc.D1.choiceContribution rows target)=
      Ssc.D1.packetCoeff rows target := by
  let r := rows.length
  let f := Ssc.D1.choiceContribution rows target
  let e : (Fin r→Fin (m+1)) ≃ Fin ((m+1)^r) := finFunctionFinEquiv
  have fits : (m+1)^r≤2^(Ssc.D1.choiceBits r m) := by
    simpa only [Ssc.D1.choiceBits,←pow_mul,Nat.mul_comm] using
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (m+1)) r
  have outside (j : ℕ) (_ : j∈Finset.range (2^(Ssc.D1.choiceBits r m))) (no : j∉Finset.range ((m+1)^r)) : f j=0 := by
    have notLt : ¬ j<(m+1)^rows.length := by simpa only [Finset.mem_range] using no
    simp [f,Ssc.D1.choiceContribution,Ssc.D1.choiceAt,notLt]
  have choice (x : Fin r→Fin (m+1)) : f (e x).val=Ssc.D1.packetChoice rows target x := by
    have yes : (e x).val<(m+1)^rows.length := (e x).isLt
    dsimp only [f,Ssc.D1.choiceContribution,Ssc.D1.choiceAt]
    rw [dif_pos yes]
    change Ssc.D1.packetChoice rows target (e.symm (e x))=_
    rw [e.symm_apply_apply]
  calc
    _ = (Finset.range ((m+1)^r)).sum f := (Finset.sum_subset (Finset.range_mono fits) outside).symm
    _ = ∑ i : Fin ((m+1)^r), f i.val := (Fin.sum_univ_eq_sum_range f _).symm
    _ = ∑ x : Fin r→Fin (m+1), f (e x).val := (e.sum_comp (fun i=>f i.val)).symm
    _ = _ := by simp only [choice]; exact ssc_d1_packet_choice_sum rows target
