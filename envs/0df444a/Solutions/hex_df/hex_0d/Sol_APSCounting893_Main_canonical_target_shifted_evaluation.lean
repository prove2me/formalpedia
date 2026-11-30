-- Prove2me | solution 1 for APSCounting893.Main.canonical_target_shifted_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:28:18.024881+00:00
-- url     : https://prove2.me/submissions/62679f5a-e3b5-4de9-b25b-f19b3ca8bd65

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_04.hex_87.Thm_APSCounting893_Main_indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle
import Theorems.hex_6f.hex_d3.Thm_APSCounting893_Main_uniform_initial_system_data
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def canonicalRootNode (q : Word × ℕ) : Word:=true::(frame q.1++q.2.bits)
lemma native_canonicalRootNode :
    ComputableTidilyInPolyTime canonicalRootNode (encPair encBits encNat) encBits :=
  bitsAppend (const [true])
    (bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat)))
def canonicalGridNode (q : Word × ℕ) : Word:=formulaNodeCode (frame q.1++q.2.bits) []
lemma native_canonicalGridNode :
    ComputableTidilyInPolyTime canonicalGridNode (encPair encBits encNat) encBits :=
  native_formulaNodeCode.comp
    ((bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
      (natBits.comp (snd encBits encNat))).prod (const (encMid:=encList encNat) []))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma canonical_target_shifted_evaluation_proof
    (F m T B a : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+50987) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 25 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (p : MvPolynomial (Fin (m x+1)) ℚ),
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(m x+1)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i) p := by
  have hn:=binary_add' hm (const 1)
  obtain ⟨J,count,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCount,hCountValue,hJValue⟩:=
    uniform_initial_system_data F m T (fun _=>0) (fun _=>0) degree j c h
      hBits hHeight hm hT (const 0) (const 0) hDegree
  let rootMag:=fun q : Word × ℕ=>rationalNodeMagnitude (canonicalRootNode q)
  let rootSign:=fun q : Word × ℕ=>rationalNodeSign (canonicalRootNode q)
  let rootDen:=fun q : Word × ℕ=>rationalNodeDenominator (canonicalRootNode q)
  let oldMag:=fun q : Word × ℕ=>List.replicate 13 true++coeffMag q
  let oldSign:=fun q : Word × ℕ=>List.replicate 13 true++coeffSign q
  let oldDen:=fun q : Word × ℕ=>List.replicate 13 true++coeffDen q
  let index:=fun q : Word × ℕ=>q.2+1
  have hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat:=
    binary_add' (snd encBits encNat) (const 1)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle J
      (fun x=>m x+1) B a index oldMag oldSign oldDen rootMag rootSign rootDen
      (j+28778) cj dj hJ hJHeight hn hB ha hIndex
      (bitsAppend (const (List.replicate 13 true)) hCoeffMag)
      (bitsAppend (const (List.replicate 13 true)) hCoeffSign)
      (bitsAppend (const (List.replicate 13 true)) hCoeffDen)
      (native_rationalNodeMagnitude.comp native_canonicalRootNode)
      (native_rationalNodeSign.comp native_canonicalRootNode)
      (native_rationalNodeDenominator.comp native_canonicalRootNode)
      (by intro x i;dsimp only [oldDen];rw [hJCarry];exact hCoeffPositive x i)
      (fun x i=>hJPos (canonicalRootNode (x,i)))
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+28778+22209=j+50987:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 13 true++x)).trans (hJCarry x)
  · intro x hLength hPositiveDegrees hTuple p hSupport hCoefficients
    dsimp only
    have hRoots:=(hJValue x hLength hPositiveDegrees hTuple).1
    have hOriginal : ∀ t : Fin ((B x)^(m x+1)),
        (if (J (oldSign (x,t.val))).testBit 0 then -(J (oldMag (x,t.val)) : ℚ)
          else (J (oldMag (x,t.val)) : ℚ))/(J (oldDen (x,t.val)) : ℚ)=
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x)) := by
      intro t
      simp only [oldSign,oldMag,oldDen,hJCarry]
      exact hCoefficients t
    have hIndexBound : ∀ i : Fin (m x+1),index (x,i.val) ≤ x.length := by
      intro i
      dsimp only [index]
      have hi:=i.isLt
      omega
    have hh:=hValue x p hLength hSupport hOriginal hIndexBound
    change rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
      MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+
        rationalNodeValue J (canonicalRootNode (x,i.val))) p at hh
    simp only [canonicalRootNode,hRoots] at hh
    exact hh
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T B a : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+50987) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 25 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (p : MvPolynomial (Fin (m x+1)) ℚ),
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(m x+1)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i) p := by
  exact canonical_target_shifted_evaluation_proof F m T B a degree coeffMag coeffSign coeffDen j c h hBits hHeight hm hT hB ha hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive
