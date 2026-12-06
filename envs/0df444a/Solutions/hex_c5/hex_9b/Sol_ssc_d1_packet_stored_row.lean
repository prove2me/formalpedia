-- Prove2me | solution 1 for ssc_d1_packet_stored_row
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:42.900887+00:00
-- url     : https://prove2.me/submissions/272b143d-9f34-4899-9d28-5558ae8bd23f

import Theorems.hex_78.hex_f2.Thm_ssc_d1_stored_port_forms
namespace StoredRowProof
private theorem ofFnGet {X : Type} {n : ℕ} (f : Fin n→X) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp
private theorem mapGet {X : Type} {n : ℕ} (f : X→X) (v : Vector X n) (i : Fin n) : (v.map f).get i=f (v.get i) := by
  change (v.map f)[i.val]=f v[i.val]; simp
end StoredRowProof

theorem solution {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p m : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (one : X) (read : X→R)
    (correct : ops.Correct read) (unit : read one=1)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K)
    (ins : Fin m ≃ L.PacketIncoming p g k) (j : Fin (Ssc.D1.portsIn L.rowSide g).card) (args : List Bool) :
    let row := ops.readRow one args (L.storeRow ops W Q g k ins j)
    let expected := L.packetAffine (p:=p) (fun e l => read (W e l)) (fun e t l => read (Q e t l)) g k (L.packetCode g k args) j
    read row.1=expected.1 ∧ ∀ i, read (row.2.get i)=expected.2 (ins i) := by
  let pos := Ssc.D1.groupedPosition L.rowSide ⟨g,j⟩
  let packed := L.packetCode g k args
  let scalar := L.localTerm (fun e l => read (W e l)) g j packed
  obtain ⟨forms,selector⟩ := ssc_d1_stored_port_forms L ops read correct g k args
  have base : read (ops.formAt args (L.portForm ops g k (W pos)))=scalar := by
    apply (forms (W pos)).trans
    unfold scalar Ssc.D1.TileLayout.localTerm
    apply Finset.sum_congr rfl
    intro e _
    by_cases side : L.colSide e=g
    · simp [side,pos,packed]
    · simp [side,Ssc.D1.columnValue,Ssc.D1.localBits]
  let bit := (args[L.selectorIndex g k j]?).getD false
  dsimp only [Ssc.D1.RingCode.readRow,Ssc.D1.TileLayout.storeRow,Ssc.D1.TileLayout.packetAffine]
  change _ ∧ _
  simp only [←selector j]
  cases hb : bit with
  | false =>
    have no : (args[L.selectorIndex g k j]?).getD false=false := hb
    simp only [no,Bool.false_eq_true,if_false,Ssc.D1.selector,correct.2.2.1,unit,StoredRowProof.mapGet,StoredRowProof.ofFnGet,correct.1,zero_sub]
    exact ⟨congrArg (fun x:R=>1-x) base,fun _ => rfl⟩
  | true =>
    have yes : (args[L.selectorIndex g k j]?).getD false=true := hb
    simp only [yes,if_true,Ssc.D1.selector,StoredRowProof.ofFnGet]
    exact ⟨base,fun _ => rfl⟩
