-- Prove2me | solution 1 for ssc_d1_packet_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:32.171895+00:00
-- url     : https://prove2.me/submissions/d5c5774c-a3be-4733-93c4-2f21915bb864

import Definitions.hex_0e.hex_7a.Def_SscPlacement
import Theorems.hex_65.hex_b3.Thm_ssc_d1_packet_slots


theorem solution {M a r H : ℕ} (colors : Fin M → Ssc.D1.Labels a r)
    (capacity : ∀ label, (Finset.univ.filter (fun e => colors e=label)).card ≤ H*2^a) :
    Function.Injective (Ssc.D1.placeEdge colors capacity) ∧
    ∀ e, (Ssc.D1.packetSlots (Ssc.D1.placeEdge colors capacity e)).1.2 = colors e := by
  have invol := (ssc_d1_packet_slots a r H).1
  constructor
  · intro i j equal
    have raw := invol.injective equal
    let ci := Ssc.D1.copyIndex colors capacity i
    let cj := Ssc.D1.copyIndex colors capacity j
    change ((ci.1,colors i),Ssc.D1.slotDigits ci.2) = ((cj.1,colors j),Ssc.D1.slotDigits cj.2) at raw
    have same := congrArg (fun z => z.1.2) raw
    have copies : ci = cj := Prod.ext (congrArg (fun z => z.1.1) raw)
      (Ssc.D1.slotDigits.injective (congrArg Prod.snd raw))
    have idx := congrArg Fin.val (finProdFinEquiv.symm.injective copies)
    change (Ssc.D1.indexInClass colors i).val = (Ssc.D1.indexInClass colors j).val at idx
    unfold Ssc.D1.indexInClass at idx
    simp only [Finset.orderIsoOfFin_symm_apply] at idx
    change colors i = colors j at same
    rw [same] at idx
    apply (List.idxOf_inj (l := (Finset.univ.filter (fun e => colors e=colors j)).sort)
      (by simp [same] : i ∈ (Finset.univ.filter (fun e => colors e=colors j)).sort)).mp
    exact idx
  · intro e
    unfold Ssc.D1.placeEdge
    exact congrArg (fun z => z.1.2) (invol _)
