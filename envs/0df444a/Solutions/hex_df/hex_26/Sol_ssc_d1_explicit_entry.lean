-- Prove2me | solution 1 for ssc_d1_explicit_entry
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:54.466201+00:00
-- url     : https://prove2.me/submissions/49da7cf8-02ac-4e60-b16b-50db73675540

import Theorems.hex_ec.hex_dd.Thm_ssc_d1_explicit_quotient
import Theorems.hex_e5.hex_3f.Thm_ssc_d1_odd_order
import Theorems.hex_40.hex_c6.Thm_ssc_d1_crossing_kernel
import Theorems.hex_8c.hex_b3.Thm_ssc_d1_crossing_valuation
import Theorems.hex_12.hex_ca.Thm_ssc_d1_grid_valuation
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
import Theorems.hex_ef.hex_79.Thm_ssc_d1_slot_tile_groups
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port


theorem solution {X R K : Type} [CommRing R] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (hom : Ssc.D1.dyadicIntegers →+* R)
    (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (integer : ℤ → X) (cast : ∀ k : ℤ, read (integer k)=(k:R)) (p : ℕ) (prec : (2:R)^p=0)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val) (z diagonal : X)
    (onDiag : read diagonal=(Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
      (some (Ssc.D1.packetCenter a+shift))).eval₂ hom (read z))
    (e j : Fin n) (cross : L.rowSide e≠L.colSide j) :
    let t := Ssc.D1.tileAt L.place L.coord.val j
    Ssc.D1.portWeight hom L.place shift (read z) e j =
      (Finset.range p).sum (fun b => ((2:R)^(b+1)*read (L.explicitTable ops integer shift p z diagonal e t b))*
        (((L.place j).2.val/2^(L.coord.val+1):ℕ):R)^b) := by
  classical
  let t := Ssc.D1.tileAt L.place L.coord.val j
  let center := Ssc.D1.packetCenter a
  let node := center+shift
  let x := (L.place e).2
  let y := (L.place j).2
  let slot := Ssc.D1.displacementIndex x y
  let num := y.val/2^(L.coord.val+1)
  have dest : L.rowSide e≠(L.endpoints t).2 := cross
  by_cases key : (L.place e).1=(L.place j).1
  · have key' : (L.place e).1=t.1 := key
    obtain ⟨bits,sameDest⟩ := (ssc_d1_slot_tile_groups L.place L.symbols L.coord e).2.2 t key' dest
    have gate : (L.place e).1=t.1 ∧ L.rowSide e=(L.endpoints t).1 ∧ L.rowSide e≠(L.endpoints t).2 := ⟨key',sameDest,dest⟩
    let δ := Ssc.D1.centeredGridRep center shift
    have reduces : (δ:Ssc.D1.Grid a)=shift := by simp [δ,Ssc.D1.centeredGridRep]
    have nz : δ≠0 := fun h => active (by simpa [h] using reduces.symm)
    have iv := ssc_d1_grid_valuation shift active δ reduces
    have equalBit : x.val.testBit (padicValInt 2 δ)=t.2.val.testBit (padicValInt 2 δ) := by rwa [iv.1,level]
    obtain ⟨_,d,odd,split,bound⟩ := ssc_d1_crossing_valuation δ nz x.val t.2.val equalBit
    let h := δ-(t.2.val:ℤ)+x.val
    let v := Ssc.D1.oddOrder L.coord.val h
    let oddPart := h/2^v
    have choice := ssc_d1_odd_order L.coord.val h ⟨padicValInt 2 h,bound.trans_eq (iv.1.trans level),d,odd,split⟩
    have vi : v ≤ L.coord.val := choice.1
    have va := vi.trans L.coord.isLt.le
    have offset : (node.val:ℤ)-slot.val=2^v*oddPart-2^(L.coord.val+1)*num := by
      have index := (ssc_d1_packed_kernel L.place inj).2.1 x y
      have centerValue : (center.val:ℤ)=(2:ℤ)^a := by exact_mod_cast (ssc_d1_packed_kernel L.place inj).1
      change (slot.val:ℤ)=(2:ℤ)^a+y.val-x.val at index
      have decomposition : (t.2.val:ℤ)+2^(L.coord.val+1)*(num:ℤ)=y.val := by
        exact_mod_cast Nat.mod_add_div y.val (2^(L.coord.val+1))
      have split' : ((node.val:ℤ)-center.val)-(t.2.val:ℤ)+x.val=2^v*oddPart := choice.2.2
      linarith only [index,centerValue,decomposition,split']
    let P := Ssc.D1.integralPortShift center shift (some slot)
    let Q := Ssc.D1.integralPortShift center shift (some node)
    have hn : node≠center := fun eq => active (add_left_cancel (eq.trans (add_zero center).symm))
    have high : (2:R)^(p+1)=0 := by simp [pow_succ,prec]
    have entries := (ssc_d1_crossing_kernel hom center node slot p L.coord.val v num va vi oddPart choice.2.1 offset
      P Q (ssc_d1_integral_port center shift slot) (ssc_d1_integral_port center shift node) (read z) high).1
    have port : Ssc.D1.portWeight hom L.place shift (read z) e j=P.eval₂ hom (read z) := by
      unfold Ssc.D1.portWeight Ssc.D1.packedPort
      rw [if_pos key]
    rw [port,entries,←onDiag]
    apply Finset.sum_congr rfl
    intro b _
    rw [←ssc_d1_explicit_quotient ops read ok integer cast p a L.coord.val v va vi prec oddPart choice.2.1 z diagonal b]
    change _ = (2^(b+1)*read (L.explicitTable ops integer shift p z diagonal e t b))*(num:R)^b
    rw [Ssc.D1.TileLayout.explicitTable,if_pos gate]
  · have kt : (L.place e).1≠t.1 := key
    have no : ¬((L.place e).1=t.1 ∧ L.rowSide e=(L.endpoints t).1 ∧ L.rowSide e≠(L.endpoints t).2) := fun h => kt h.1
    rw [ssc_d1_zero_port hom L.place shift (read z) e j key]
    change 0=(Finset.range p).sum (fun b => ((2:R)^(b+1)*read (L.explicitTable ops integer shift p z diagonal e t b))*(num:R)^b)
    simp [Ssc.D1.TileLayout.explicitTable,no,ok.1]
