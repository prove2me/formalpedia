-- Prove2me | solution 1 for ssc_d1_packet_locality
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:06.735041+00:00
-- url     : https://prove2.me/submissions/dc921571-00fb-4576-8af7-a19a12cb38db

import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation
import Theorems.hex_83.hex_3e.Thm_ssc_d1_tile_mode_index
private theorem wordAt {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (g : Fin r) (k : K) (x : Fin (L.edgeCount g) → Bool)
    (j : Fin (L.edgeCount g)) (belongs : (L.childSlot g j).1=k) :
    L.packetWord g k ((L.packetPortList g k).map x) j=x j := by
  have mem : j∈L.packetPortList g k := by simp [Ssc.D1.TileLayout.packetPortList,belongs]
  simp [Ssc.D1.TileLayout.packetWord,List.getElem?_map,List.getElem?_idxOf mem]

private theorem readPackedRow {K : Type} {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (i : Fin (Ssc.D1.portsIn L.rowSide g).card) (x : Fin (L.edgeCount g) → Bool) :
    Ssc.D1.groupedRead L.rowSide L.colSide g i (L.childBits g x)=x (finSumFinEquiv (.inl i)) := by
  let bits := (Equiv.sumArrowEquivProdArrow _ _ Bool) ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)) x)
  have split : Ssc.D1.groupBits L.rowSide L.colSide g (L.childBits g x)=bits := (Ssc.D1.groupBits L.rowSide L.colSide g).apply_symm_apply _
  unfold Ssc.D1.groupedRead
  rw [split]
  rfl

private theorem readPackedCol {R K : Type} [CommRing R] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (j : Fin n) (belongs : L.colSide j=g) (x : Fin (L.edgeCount g) → Bool) :
    Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g (L.childBits g x) j=
      if x ((L.numberedPorts g).symm (.inr ⟨j,belongs⟩)) then 1 else 0 := by
  let bits := (Equiv.sumArrowEquivProdArrow _ _ Bool) ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)) x)
  have split : Ssc.D1.groupBits L.rowSide L.colSide g (L.childBits g x)=bits := (Ssc.D1.groupBits L.rowSide L.colSide g).apply_symm_apply _
  unfold Ssc.D1.columnValue
  rw [split,Ssc.D1.localBits,dif_pos belongs]
  rfl

private theorem sameColumn {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (k : K) (x : Fin (L.edgeCount g) → Bool) (j : Fin n) (belongs : L.colSide j=g) (packet : (L.place j).1=k) :
    Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g (L.childBits g x) j =
      Ssc.D1.columnValue L.rowSide L.colSide g (L.packetCode g k ((L.packetPortList g k).map x)) j := by
  let e := (L.numberedPorts g).symm (Sum.inr ⟨j,belongs⟩)
  have key : (L.childSlot g e).1=k := by simp [Ssc.D1.TileLayout.childSlot,e,packet]
  rw [Ssc.D1.TileLayout.packetCode,readPackedCol L g j belongs,readPackedCol L g j belongs,wordAt L g k x e key]

private theorem sameRow {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (k : K) (x : Fin (L.edgeCount g) → Bool) (i : Fin (Ssc.D1.portsIn L.rowSide g).card) (packet : L.rowPacket g i=k) :
    Ssc.D1.groupedRead L.rowSide L.colSide g i (L.childBits g x) =
      Ssc.D1.groupedRead L.rowSide L.colSide g i (L.packetCode g k ((L.packetPortList g k).map x)) := by
  let e : Fin (L.edgeCount g) := finSumFinEquiv (.inl i)
  have index : L.numberedPorts g e=.inl (Ssc.D1.portNumber L.rowSide g i) := by
    change ((Ssc.D1.portNumber L.rowSide g).sumCongr (Ssc.D1.portNumber L.colSide g)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have key : (L.childSlot g e).1=k := by rw [Ssc.D1.TileLayout.childSlot,index]; exact packet
  rw [Ssc.D1.TileLayout.packetCode,readPackedRow,readPackedRow,wordAt L g k x e key]

theorem solution {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (zero : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (β : Ssc.D1.ModeCode (L.counts p) p) (g : Fin r) (k : K) (x : Fin (L.edgeCount g) → Bool) :
    L.packetScalar W Q g β k (L.childBits g x)=L.packetScalar W Q g β k (L.packetCode g k ((L.packetPortList g k).map x)) := by
  classical
  let A := L.childBits g x
  let B := L.packetCode g k ((L.packetPortList g k).map x)
  have localTerm (j : Fin (Ssc.D1.portsIn L.rowSide g).card) (pk : L.rowPacket g j=k) : L.localTerm W g j A=L.localTerm W g j B := by
    unfold Ssc.D1.TileLayout.localTerm
    apply Finset.sum_congr rfl
    intro u _
    by_cases grp : L.colSide u=g
    · simp only [grp,if_true]
      by_cases right : (L.place u).1=k
      · rw [show Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g A u=_ from sameColumn L g k x u grp right]
      · have diff : (L.place (Ssc.D1.groupedPosition L.rowSide ⟨g,j⟩)).1≠(L.place u).1 := fun eq => right (eq.symm.trans pk)
        rw [zero _ _ diff,zero_mul,zero_mul]
    · simp [grp]
  have rows : L.packetRows p W Q g k A=L.packetRows p W Q g k B := by
    apply List.map_congr_left
    intro j hj
    have pk : L.rowPacket g j=k := by simpa using (List.mem_filter.mp hj).2
    have read : Ssc.D1.groupedRead L.rowSide L.colSide g j A=Ssc.D1.groupedRead L.rowSide L.colSide g j B := sameRow L g k x j pk
    unfold Ssc.D1.TileLayout.packetAffine
    rw [read,localTerm j pk]
  unfold Ssc.D1.TileLayout.packetScalar
  rw [rows]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  have pk : L.sourcePacket g m=k := (Finset.mem_filter.mp hm).2
  unfold Ssc.D1.TileLayout.sourcePower
  congr 1
  let mode := L.address m.1 g m.2
  have owner : (L.endpoints mode.1).2=g := congrArg Prod.snd ((ssc_d1_tile_mode_index (R:=ℕ) (L.modeEnds p)).1 m.1 ⟨g,m.2⟩)
  change Ssc.D1.tileMoment L.place L.coord.val mode.1 mode.2.val (Ssc.D1.columnValue L.rowSide L.colSide g A) =
    Ssc.D1.tileMoment L.place L.coord.val mode.1 mode.2.val (Ssc.D1.columnValue L.rowSide L.colSide g B)
  unfold Ssc.D1.tileMoment
  apply Finset.sum_congr rfl
  intro j hj
  have same : Ssc.D1.tileAt L.place L.coord.val j=mode.1 := (Finset.mem_filter.mp hj).2
  have grp : L.colSide j=g := (congrArg (fun t => (L.endpoints t).2) same).trans owner
  have packet : (L.place j).1=k := (congrArg Prod.fst same).trans pk
  rw [show Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g A j=_ from sameColumn L g k x j grp packet]
