-- Prove2me | solution 1 for ssc_d1_physical_child
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:39.513261+00:00
-- url     : https://prove2.me/submissions/6938c44d-1007-4858-a284-68ccd8d09ea4

import Definitions.hex_57.hex_e5.Def_SscChildNetwork
import Theorems.hex_bc.hex_fc.Thm_ssc_d1_group_packet_entries
import Theorems.hex_ce.hex_94.Thm_ssc_d1_packet_locality
import Theorems.hex_2e.hex_6e.Thm_ssc_d1_child_ports


theorem solution {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (injective : Function.Injective L.place)
    (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (off : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (support : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (left : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (right : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) (g : Fin r) (β : Ssc.D1.ModeCode (L.counts p) p) :
    let retained := Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re
    let P := Ssc.D1.groupedRows (fun t => (Ssc.D1.portsIn L.rowSide t).card) retained
      (Ssc.D1.groupedRead L.rowSide L.colSide) (L.localTerm W) (L.coefficients (p:=p) Q)
    Ssc.D1.codedChild P (L.sources p) β g=L.childContraction W Q lv rv lp rp left right le re g β := by
  classical
  let retained := Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re
  dsimp only
  rw [ssc_d1_group_packet_entries L W Q retained support β g]
  unfold Ssc.D1.TileLayout.childContraction
  apply Finset.sum_congr rfl
  intro x _
  have reads := (ssc_d1_child_ports L injective g).2.2.2 x
  apply congrArg₂ (fun u v : R => u*v)
  · unfold retained Ssc.D1.retainedEntry Ssc.D1.localVertexProduct
    rw [Fintype.prod_sum_type]
    apply congrArg₂ (fun u v : R => u*v)
    · rw [Finset.prod_subtype (Finset.univ.filter (fun j => lv j=g)) (p:=fun j => lv j=g) (by simp)]
      apply Finset.prod_congr rfl
      intro v _
      simp only [Ssc.D1.TileLayout.oldEntry,Sum.elim_inl,Ssc.D1.TileLayout.retainedPorts]
      congr 1
      exact ((reads (lp v.val)).1 (fun e he => (left v.val e he).trans v.property)).symm
    · rw [Finset.prod_subtype (Finset.univ.filter (fun j => rv j=g)) (p:=fun j => rv j=g) (by simp)]
      apply Finset.prod_congr rfl
      intro v _
      simp only [Ssc.D1.TileLayout.oldEntry,Sum.elim_inr,Ssc.D1.TileLayout.retainedPorts]
      congr 1
      exact ((reads (rp v.val)).2 (fun e he => (right v.val e he).trans v.property)).symm
  · apply Finset.prod_congr rfl
    intro k _
    exact ssc_d1_packet_locality L W Q off β g k x
