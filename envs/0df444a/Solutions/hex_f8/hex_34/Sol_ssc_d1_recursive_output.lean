-- Prove2me | solution 1 for ssc_d1_recursive_output
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:04.320067+00:00
-- url     : https://prove2.me/submissions/15a4f24b-1dd5-475d-87e8-f1c129f7f0a5

import Definitions.hex_14.hex_d7.Def_SscSchedule
import Theorems.hex_ac.hex_f9.Thm_ssc_d1_recursive_value
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_e7.hex_eb.Thm_ssc_d1_extension_contraction


theorem solution (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ} (mon : f.Monic)
    (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell : 0<I.ell) (prec : 0<I.prec) :
    Ssc.D1.treeOutput I entry mon = Ssc.D1.record I (Ssc.D1.value I entry) := by
  classical
  let G := Ssc.D1.rootNetwork I entry mon
  let red := Ssc.D1.towerTransfer (Ssc.D1.residueHom I.prec) f I.ell
  let modf := Ssc.D1.integralModulus f (ZMod (2^I.prec))
  let embed := Ssc.D1.intoTower modf I.ell
  let A := fun v : Fin I.left => fun bits => embed (entry (.inl v) bits)
  let B := fun v : Fin I.right => fun bits => embed (entry (.inr v) bits)
  have cast (x : Ssc.D1.modularTower f I.ell I.prec) : red (Ssc.D1.freezeEntry mon I.ell I.prec x)=x :=
    (ssc_d1_frozen_entry mon degree I.ell I.prec x).1
  have value : red G.value=∑ x : Fin I.edges → Bool,
      Ssc.D1.vertexProduct I.leftPort A x * Ssc.D1.vertexProduct I.rightPort B x := by
    change red (∑ x : Fin I.edges → Bool,
      (∏ i : Fin I.left, Ssc.D1.freezeEntry mon I.ell I.prec (A i ((I.leftPort i).map x))) *
      ∏ i : Fin I.right, Ssc.D1.freezeEntry mon I.ell I.prec (B i ((I.rightPort i).map x)))=_
    simp only [map_sum,map_mul,map_prod,cast,Ssc.D1.vertexProduct]
  let _ : Fact (1<2^I.prec) := ⟨Nat.one_lt_pow prec.ne' (by decide)⟩
  have mpos : 0<modf.natDegree := by
    change 0<(f.map (Int.castRingHom (ZMod (2^I.prec)))).natDegree
    rwa [mon.natDegree_map]
  have base := ssc_d1_extension_contraction I entry modf (mon.map _) mpos prec
  unfold Ssc.D1.treeOutput Ssc.D1.record
  change ((List.finRange I.ell).flatMap (fun j => (List.finRange I.prec).map (fun i =>
    ((Ssc.D1.baseCoordinate (mon.map _) I.ell (Ssc.D1.evaluateTree mon I.ell (Ssc.D1.choosePlacement I.s) 0 G I.prec) j.val).val).testBit i.val)))=_
  rw [ssc_d1_recursive_value mon degree irr I.ell ell (Ssc.D1.choosePlacement I.s) 0 G I.prec]
  change ((List.finRange I.ell).flatMap (fun j => (List.finRange I.prec).map (fun i =>
    ((Ssc.D1.baseCoordinate (mon.map _) I.ell (red G.value) j.val).val).testBit i.val)))=_
  rw [value]
  apply congrArg (fun block : Fin I.ell → List Bool => (List.finRange I.ell).flatMap block)
  funext j
  rw [show Ssc.D1.baseCoordinate (mon.map _) I.ell
    (∑ x : Fin I.edges → Bool, Ssc.D1.vertexProduct I.leftPort A x*Ssc.D1.vertexProduct I.rightPort B x) j.val =
      (Ssc.D1.value I entry).coeff j.val from base j.val j.isLt]
