-- Prove2me | solution 1 for ssc_d1_machine_recover_block
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:17.328554+00:00
-- url     : https://prove2.me/submissions/dececd9b-e514-4c72-ba05-782c551411ef

import Definitions.hex_f5.hex_d9.Def_SscHermiteBlock
import Theorems.hex_74.hex_f0.Thm_ssc_tm_packed_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Theorems.hex_6b.hex_f9.Thm_ssc_d1_hermite_origin
import Theorems.hex_41.hex_3f.Thm_ssc_d1_rational_recovery

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ {f : Polynomial ℤ} {d k : ℕ} {G : PortNetwork (integralTower f (k+1))}
      (P : CallPlacement G) (mon : f.Monic) (low : ∀v,Vector (ZMod (2^v)) (d+1)) (p : ℕ)
      (child : ∀H : PortNetwork (integralTower f (k+1)),H.edges<G.edges→(v : ℕ)→SampleBlock d k v),
      let h := (3*G.edges+P.u-1)/P.u
      let rows := HermiteBlock.cache (P.blockJets mon low p child)
      let word := (packed (![natWord (2^(P.a+1)),natWord (packetCenter P.a).val,natWord P.u,natWord h,natWord p,
        natWord (d+1),natWord (k+1),rows] : Store 8)).map Ssc.bit
      ∃steps≤(word.length+2)^D,HaltsUsing M word (fun b=>b=(TapeCodec.block d k p).write (P.blockRecover mon low p child))
        steps ((word.length+2)^D) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let A := fun j : Fin 8=>size (argument j)
  let f := fun s : Store 8=>HermiteBlock.block (s 0).length (s 1).length (s 2).length (s 3).length
    (s 4).length (s 5).length (s 6).length (s 7)
  let F : Routine f := HermiteBlock.routine alu (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (argument 7)
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_packed_function F
  refine ⟨q,M,D,pos,?_⟩; intro pol d k G P mon low p child
  let h := (3*G.edges+P.u-1)/P.u
  let c := packetCenter P.a
  let rows := HermiteBlock.cache (P.blockJets mon low p child)
  let s : Store 8 := ![natWord (2^(P.a+1)),natWord c.val,natWord P.u,natWord h,natWord p,natWord (d+1),natWord (k+1),rows]
  let alg : JetProduct.Sound := fun x y D E=>⟨(ssc_d1_fraction_operations x y D E).2.1,(ssc_d1_fraction_operations x y D E).2.2.2⟩
  let add : JetUnits.Sound := fun x y D=>⟨(ssc_d1_fraction_operations x y D D).1,(ssc_d1_fraction_operations x y D D).2.2.1⟩
  have real := HermiteBlock.correct ssc_d1_grid_fraction alg add ssc_d1_hermite_origin c P.u G.edges p (P.blockJets mon low p child)
  have val : f s=(TapeCodec.block d k p).write (P.blockRecover mon low p child) := by
    change HermiteBlock.block (natWord (2^(P.a+1))).length (natWord c.val).length (natWord P.u).length (natWord h).length
      (natWord p).length (natWord (d+1)).length (natWord (k+1)).length rows=_
    simp only [lengthNat]
    exact real.trans (by simp only [ssc_d1_rational_recovery,CallPlacement.blockRecover,JetCoordinateTape.coord,c])
  simpa only [val] using run s
