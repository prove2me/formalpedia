-- Prove2me | solution 1 for ssc_d1_block_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:04.444705+00:00
-- url     : https://prove2.me/submissions/3cd7e241-9fd1-443f-ba58-c188747ec467

import Theorems.hex_01.hex_a2.Thm_ssc_d1_block_sample
import Theorems.hex_75.hex_55.Thm_ssc_d1_block_jet_coordinate
import Theorems.hex_6d.hex_56.Thm_ssc_d1_sample_polynomial
import Theorems.hex_29.hex_cc.Thm_ssc_d1_tower_interpolation
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
namespace BlockRecoveryProof
open Ssc.D1

@[simp] private theorem lookup {A : Type} {n : ℕ} (a : Fin n → A) (i : Fin n) : (Vector.ofFn a).get i=a i := by
  change (Vector.ofFn a)[i.val]=_
  simp

private theorem interpolate {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k v : ℕ) (pos : 0<v) (degree : f.natDegree=d+1)
    (low : Vector (ZMod (2^v)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^v)))
    (samples : (Fin (d+1) → Bool) → SampleBlock d k v) (F : Polynomial (modularTower f (k+1) v))
    (enough : F.natDegree < 2^(d+1)) (atWord : ∀ w, RingCode.decodeTower f v (samples w)=F.eval (samplePoint f (k+1) v w)) :
    RingCode.readPolynomial (RingCode.decodeTower f v) (RingCode.towerInterpolant low samples)=F := by
  cases v with
  | zero => omega
  | succ v => exact ssc_d1_tower_interpolation mon irr d k v degree low coeff samples F enough atWord

end BlockRecoveryProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (P : Ssc.D1.CallPlacement G) (p : ℕ) (hp : 0<p)
    (enough : G.edges*(2*2^P.a-1)<2^(d+1))
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → Ssc.D1.SampleBlock d k v)
    (correct : ∀ H smaller v, 0<v → Ssc.D1.RingCode.decodeTower f v (child H smaller v)=
      Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1) H.value) :
    P.blockRecover mon low p child=
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by
  classical
  let A := Ssc.D1.vertexProduct G.leftPort G.leftEntry
  let B := Ssc.D1.vertexProduct G.rightPort G.rightEntry
  let b := Ssc.D1.packetCenter P.a
  let slots := Ssc.D1.packedPort P.place
  let precision : Ssc.D1.Grid P.a → ℕ := Ssc.D1.nodePrecision P.u G.edges p
  let red := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1)
  let readJets := fun s => Ssc.D1.RingCode.readPolynomial (Ssc.D1.RingCode.decodeTower f (precision s)) (P.blockJets mon low p child s)
  let active := (Finset.univ.erase 0).filter (fun s : Ssc.D1.Grid P.a => 0 < (3*G.edges+P.u-1)/P.u*(P.u-Ssc.D1.gridLevel s))
  have positive (s : Ssc.D1.Grid P.a) : 0<precision s := by dsimp [precision,Ssc.D1.nodePrecision]; omega
  obtain ⟨jets,spec,finish⟩ := ssc_d1_sample_polynomial P.u p (k+1) P.positive P.width f mon b slots
    (ssc_d1_packed_kernel P.place P.injective).2.2 A B
  have supplied (s) (hs : s∈active) : readJets s=(jets s).map (red (precision s)) := by
    obtain ⟨nz,pos⟩ := Finset.mem_filter.mp hs
    have act : Ssc.D1.activeShift P.u s := ⟨(Finset.mem_erase.mp nz).1,by
      by_contra! large
      have diff : P.u-Ssc.D1.gridLevel s=0 := Nat.sub_eq_zero_of_le large
      simp [diff] at pos⟩
    apply BlockRecoveryProof.interpolate mon irr d k (precision s) (positive s) degree (low _) (coeff _)
    · exact (Polynomial.natDegree_map_le ..).trans_lt ((spec s).1.trans_lt enough)
    · intro w
      exact (ssc_d1_block_sample mon d k degree low coeff G P p hp child correct s act w).trans ((spec s).2 _)
  have coord (j : Fin (k+1)) (i : Fin (d+1)) :
      ((P.blockRecover mon low p child).get j).get i=
        ((Ssc.D1.RingCode.encodeTower d k mon p (red p G.value)).get j).get i := by
    simp only [Ssc.D1.CallPlacement.blockRecover,Ssc.D1.RingCode.encodeTower,BlockRecoveryProof.lookup]
    refine Eq.trans ?_ (finish readJets supplied j.val i.val)
    apply congrArg (Ssc.D1.recoverResidues P.u G.edges p (Ssc.D1.centeredGridRep b))
    funext s n
    exact (ssc_d1_block_jet_coordinate mon d k (precision s) degree (positive s) (P.blockJets mon low p child s) n j i).symm
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  exact coord ⟨j,hj⟩ ⟨i,hi⟩
