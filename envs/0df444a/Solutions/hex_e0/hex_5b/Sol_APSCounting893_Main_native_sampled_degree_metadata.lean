-- Prove2me | solution 1 for APSCounting893.Main.native_sampled_degree_metadata
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:33:25.04541+00:00
-- url     : https://prove2.me/submissions/76a8390a-bdb1-45dc-9a13-90691d8aae13

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0 < (encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length ≤ (gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length ≤ C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length ≤ C.encode.length := by
  have hh : C.outputs.length ≤ (C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1 ≤ I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma integer_list_count_le_encoding (xs : List ℤ) : xs.length ≤ (encodeList encodeInt xs).length := by
  have hh : xs.length ≤ (xs.flatMap encodeInt).length:=by
    induction xs with
    | nil=>rfl
    | cons z zs ih=>
      have hz : 0 < (encodeInt z).length:=by simp [encodeInt]
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [encodeList,List.length_append]
  omega
lemma sampled_input_dimension_length (I : ReducedCircuit) (theta : SampleTuple I) :
    I.n+(I.n+1)+1 ≤ (encodeSample I theta).length := by
  have hC:=I.dimension_le_encode
  have hTheta:=integer_list_count_le_encoding (List.ofFn theta)
  simp only [List.length_ofFn] at hTheta
  simp only [encodeSample,List.length_append]
  omega
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_sampled_degree_metadata_proof :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        let x:=encodeSample I theta
        n x=I.n ∧ bound x=2^(I.C.gates.length+1) ∧
        I.n+(I.n+1)+1 ≤ x.length ∧
        (∀ k : Fin (I.n+(I.n+1)),degree (x,k.val)=I.homogenizingDegrees k) ∧
        degree (x,I.n+(I.n+1))=2 := by
  obtain ⟨data,hData,hDataValue⟩:=native_sampled_circuit_input_data
  obtain ⟨D,O,B,hD,hO,hB,hBValue,hDegrees⟩:=circuit_formal_degree_metadata
  let raw : Word → RawCircuit:=fun w=>(data w).1.1
  have hRaw : ComputableTidilyInPolyTime raw encBits encRawCircuit:=hData.fst'.fst'
  let n : Word → ℕ:=fun w=>(raw w).1
  let bound : Word → ℕ:=fun w=>B (raw w)
  let degree : Word × ℕ → ℕ:=fun q=>
    if q.2 < n q.1+1 then O (raw q.1,q.2) else
      if q.2 < n q.1+(n q.1+1) then 1 else 2
  have hn : ComputableTidilyInPolyTime n encBits encNat:=hRaw.fst'
  have hBound : ComputableTidilyInPolyTime bound encBits encNat:=hB.comp hRaw
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat:=
    ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (const 1)))
      (hO.comp ((hRaw.comp hx).prod hi))
      (ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (binary_add' (hn.comp hx) (const 1))))
        (const 1) (const 2))
  refine ⟨n,bound,degree,hn,hBound,hDegree,?_⟩
  intro I theta
  dsimp only
  let x:=encodeSample I theta
  have hRawValue : raw x=I.C.raw := by
    have hh:=congrArg (fun z : (RawCircuit × Word) × List (Bool × ℕ)=>z.1.1) (hDataValue I.n I.C (List.ofFn theta) I.valid)
    exact hh
  have hnValue : n x=I.n := by
    change (raw x).1=I.n
    rw [hRawValue]
    rfl
  have hBoundValue : bound x=2^(I.C.gates.length+1) := by
    change B (raw x)=_
    rw [hRawValue,hBValue]
    simp only [ArithmeticCircuit.raw,List.length_map]
  have hOutput := (hDegrees I.n I.C).2.1
  refine ⟨hnValue,hBoundValue,sampled_input_dimension_length I theta,?_,?_⟩
  · intro k
    change (if k.val < n x+1 then O (raw x,k.val) else
      if k.val < n x+(n x+1) then 1 else 2)=I.homogenizingDegrees k
    rw [hnValue,hRawValue]
    unfold ReducedCircuit.homogenizingDegrees
    have hCastValue : (Fin.cast (Nat.add_comm I.n (I.n+1)) k).val=k.val:=rfl
    rw [←hCastValue]
    generalize Fin.cast (Nat.add_comm I.n (I.n+1)) k=j
    refine Fin.addCases (fun a=>?_) (fun a=>?_) j
    · have ha : (Fin.cast I.outputCount.symm a).val=a.val:=rfl
      have hh:=hOutput (Fin.cast I.outputCount.symm a)
      simp only [Fin.val_castAdd,Fin.addCases_left,if_pos a.isLt,ha]
      exact hh
    · have hNot : ¬(Fin.natAdd (I.n+1) a).val < I.n+1:=by simp only [Fin.val_natAdd];omega
      have hSmall : (Fin.natAdd (I.n+1) a).val < I.n+(I.n+1):=by
        simp only [Fin.val_natAdd]
        have ha:=a.isLt
        omega
      simp only [Fin.addCases_right,if_neg hNot,if_pos hSmall]
  · change (if I.n+(I.n+1) < n x+1 then O (raw x,I.n+(I.n+1)) else
      if I.n+(I.n+1) < n x+(n x+1) then 1 else 2)=2
    rw [hnValue]
    rw [if_neg (by omega : ¬I.n+(I.n+1) < I.n+1),if_neg (by omega : ¬I.n+(I.n+1) < I.n+(I.n+1))]
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        let x:=encodeSample I theta
        n x=I.n ∧ bound x=2^(I.C.gates.length+1) ∧
        I.n+(I.n+1)+1 ≤ x.length ∧
        (∀ k : Fin (I.n+(I.n+1)),degree (x,k.val)=I.homogenizingDegrees k) ∧
        degree (x,I.n+(I.n+1))=2 := by
  exact native_sampled_degree_metadata_proof
