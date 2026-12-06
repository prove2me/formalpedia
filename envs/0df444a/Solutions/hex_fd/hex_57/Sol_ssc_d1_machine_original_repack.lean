-- Prove2me | solution 1 for ssc_d1_machine_original_repack
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:53.691142+00:00
-- url     : https://prove2.me/submissions/f000e4f4-5047-4fe1-8715-ea6c629f886e

import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry

open Ssc Ssc.D1 Ssc.WordCode

private theorem innerCoordinate {R : Type} [CommRing R] [Nontrivial R] (g : Polynomial R) (gm : g.Monic)
    (positive : 0<g.natDegree) (ell : ℕ) (P : Polynomial R) (j : ℕ) (hj : j<ell) (i : ℕ) :
    towerCoordinate gm ell (intoTower g ell P) j i=if i=0 then P.coeff j else 0 := by
  let Q := P.map (AdjoinRoot.of g)
  have before : (Q.modByMonic (Polynomial.X^ell)).coeff j=Q.coeff j := by
    have c := Polynomial.X_pow_dvd_iff.mp (Polynomial.dvd_modByMonic_sub Q (Polynomial.X^ell)) j hj
    rwa [Polynomial.coeff_sub,sub_eq_zero] at c
  change ((AdjoinRoot.modByMonicHom gm) ((Q.modByMonic (Polynomial.X^ell)).coeff j)).coeff i=_
  rw [before]
  dsimp only [Q]
  rw [Polynomial.coeff_map,←AdjoinRoot.mk_C (f:=g) (P.coeff j),AdjoinRoot.modByMonicHom_mk]
  have less : (Polynomial.C (P.coeff j)).degree<g.degree := by
    rw [Polynomial.degree_eq_natDegree gm.ne_zero]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast positive)
  rw [(Polynomial.modByMonic_eq_self_iff gm).mpr less]
  simp [Polynomial.coeff_C]

private theorem form {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ) (degree : f.natDegree=d+1)
    (hp : 0<p) (P : Polynomial (ZMod (2^p))) :
    let value := freezeEntry mon (k+1) p (intoTower (integralModulus f (ZMod (2^p))) (k+1) P)
    RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value)=
      EntryEncoding.block d k q (fun j=>((P.coeff j.val).val:ZMod (2^q))) := by
  letI : Fact (1<2^p) := ⟨Nat.one_lt_pow hp.ne' (by decide)⟩
  let g := integralModulus f (ZMod (2^p))
  have gm : g.Monic := mon.map _
  have gd : g.natDegree=d+1 := (mon.natDegree_map _).trans degree
  have pos : 0<f.natDegree := by omega
  let lifted := intoTower g (k+1) P
  have coord (j : Fin (k+1)) (i : Fin (d+1)) := (ssc_d1_frozen_entry mon pos (k+1) p lifted).2 q j.val j.isLt i.val
    (by rw [degree]; exact i.isLt)
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  let u : Fin (k+1) := ⟨j,hj⟩
  let v : Fin (d+1) := ⟨i,hi⟩
  have c := coord u v
  have old := innerCoordinate g gm (gd ▸ Nat.succ_pos _) (k+1) P j hj i
  change towerCoordinate (mon.map _) (k+1) lifted j i=_ at old
  change towerCoordinate (mon.map _) (k+1) _ j i=((towerCoordinate (mon.map _) (k+1) lifted j i).val:ZMod (2^q)) at c
  rw [old] at c
  simp only [RingCode.encodeTower,EntryEncoding.block,EntryEncoding.row,Vector.getElem_ofFn]
  refine c.trans ?_
  by_cases h : i=0
  · simp [h,Fin.ext_iff]
  · simp [h,Fin.ext_iff]

/-- The stream repacker turns the entry TM's base-ring output into precisely the
two-level coefficient array required at the current recursive precision. -/
theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ)
    (degree : f.natDegree=d+1) (hp : 0<p) (P : Polynomial (ZMod (2^p))) (rest : List Bool) (s : Store 11)
    (raw : s 0=(List.finRange (k+1)).flatMap (fun j=>(TapeCodec.residue p).write (P.coeff j.val))++rest)
    (old : (s 1).length=p) (new_ : (s 2).length=q) (ambient : (s 3).length=(d+1)*q)
    (count : (s 4).length=k+1) :
    let value := freezeEntry mon (k+1) p (intoTower (integralModulus f (ZMod (2^p))) (k+1) P)
    Repack.program.proc.result s 0=rest ∧ Repack.program.proc.result s 5=
      (TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value)) := by
  let xs := (List.finRange (k+1)).map (fun j=>(TapeCodec.residue p).write (P.coeff j.val))
  have src : s 0=xs.flatten++rest := by simpa only [xs,List.flatten_eq_flatMap,List.flatMap_map,Function.id_comp,id_eq] using raw
  have n : (s 4).length=xs.length := by simp [xs,count]
  have fixed (y) (hy : y∈xs) : y.length=(s 1).length := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    simp [TapeCodec.residue,old]
  obtain ⟨tail,val⟩ := Repack.run xs rest s src n fixed
  dsimp only
  rw [form mon d k p q degree hp P,EntryEncoding.blockBits]
  refine ⟨tail,val.trans ?_⟩
  simp only [new_,ambient,xs,List.flatMap_map,Function.comp_def,EntryEncoding.rowRecode]
