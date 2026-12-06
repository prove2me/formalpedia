-- Prove2me | solution 1 for ssc_d1_packet_table_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.248733+00:00
-- url     : https://prove2.me/submissions/88ac744c-c6e2-4f6e-8f79-9fbca6a33f50

import Theorems.hex_c5.hex_9b.Thm_ssc_d1_packet_stored_row
import Theorems.hex_3a.hex_90.Thm_ssc_d1_packet_stored_source
import Theorems.hex_6e.hex_c5.Thm_ssc_d1_packet_coefficient_array
import Theorems.hex_55.hex_9e.Thm_ssc_d1_packet_renumber
namespace PacketTableProof
private theorem ofFnGet {X : Type} {n : ℕ} (f : Fin n→X) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp
end PacketTableProof

theorem solution {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p m s : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (one : X) (read : X→R)
    (correct : ops.Correct read) (unit : read one=1) (scalar : ℕ→X) (numbers : ∀ j, read (scalar j)=(j:R))
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K) (β : Ssc.D1.ModeCode (L.counts p) p)
    (ins : Fin m ≃ L.PacketIncoming p g k) (outs : Fin s ≃ L.PacketOutgoing p g k) (args : List Bool) :
    read (ops.packetAt one (L.storePacket ops scalar W Q g k β ins outs) args)=
      L.packetScalar (fun e j=>read (W e j)) (fun e t j=>read (Q e t j)) g β k (L.packetCode g k args) := by
  classical
  let T := L.storePacket ops scalar W Q g k β ins outs
  let packed := L.packetCode g k args
  let actualRows := T.rows.map (ops.readRow one args)
  let weights := fun e j => read (W e j)
  let coeffs := fun e t j => read (Q e t j)
  let rows := L.packetRows p weights coeffs g k packed
  let target := fun z : L.PacketIncoming p g k => (β g z.val).val
  let selected := (List.finRange (Ssc.D1.portsIn L.rowSide g).card).filter (fun j => decide (L.rowPacket g j=k))
  have arrays : actualRows.map (fun v => (read v.1,fun i => read (v.2.get i))) =
      rows.map (fun v => (v.1,fun i => v.2 (ins i))) := by
    change ((selected.map (L.storeRow ops W Q g k ins)).map (ops.readRow one args)).map _=
      (selected.map (L.packetAffine (p:=p) weights coeffs g k packed)).map _
    simp only [List.map_map]
    apply List.map_congr_left
    intro j _
    obtain ⟨constantPart,entries⟩ := ssc_d1_packet_stored_row L ops one read correct unit W Q g k ins j args
    exact Prod.ext constantPart (funext entries)
  have targets : (fun i => T.target.get i)=(fun i=>target (ins i)) := by
    funext i
    exact PacketTableProof.ofFnGet _ _
  have localCoefficient : read (ops.coefficient one actualRows T.target)=Ssc.D1.packetCoeff rows target := by
    rw [ssc_d1_packet_coefficient_array ops one read correct unit,arrays,targets]
    exact ssc_d1_packet_renumber ins rows target
  let factor := fun i : Fin s => L.sourcePower (R:=R) g β packed (outs i).val
  let step := fun (b : ℕ × Ssc.D1.PortForm X) acc => ops.mul (ops.power one (ops.formAt args b.2) b.1) acc
  have fold (js : List (Fin s)) :
      read ((js.map (fun j => L.storeSource ops scalar g k β (outs j))).foldr step one)=(js.map factor).prod := by
    induction js with
    | nil => exact unit
    | cons j js ih =>
      rw [List.map_cons,List.foldr_cons,List.map_cons,List.prod_cons]
      change read (ops.mul _ _)=_
      rw [correct.2.2.2,ih,ssc_d1_packet_stored_source L ops one read correct unit scalar numbers]
  have prodFin : ((List.finRange s).map factor).prod=Finset.univ.prod factor := by
    change ((List.ofFn (id : Fin s → Fin s)).map factor).prod=_
    rw [List.map_ofFn]
    exact Fin.prod_ofFn _
  let scope := Finset.univ.filter (fun z : L.Outgoing p g => L.sourcePacket g z=k)
  have all : (Finset.univ.prod factor)=scope.prod (L.sourcePower (R:=R) g β packed) := by
    rw [Finset.prod_subtype scope (p:=fun z=>L.sourcePacket g z=k) (by simp [scope])]
    exact Fintype.prod_equiv outs _ _ (fun _ => rfl)
  change read (ops.mul (ops.coefficient one actualRows T.target) (T.sources.foldr step one))=_
  rw [correct.2.2.2,localCoefficient]
  have right : read (T.sources.foldr step one)=scope.prod (L.sourcePower (R:=R) g β packed) :=
    (fold (List.finRange s)).trans (prodFin.trans all)
  rw [right]
  rfl
