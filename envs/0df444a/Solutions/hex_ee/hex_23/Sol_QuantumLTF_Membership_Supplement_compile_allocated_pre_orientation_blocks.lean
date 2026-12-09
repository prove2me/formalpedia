-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_allocated_pre_orientation_blocks
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:50:50.461224+00:00
-- url     : https://prove2.me/submissions/f8236998-f531-4146-b1aa-78358209413c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7f.hex_b1.Thm_QuantumLTF_Membership_Supplement_compile_allocated_pre_orientation_amplitudes
import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
set_option autoImplicit false
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout

open scoped ComplexConjugate

private theorem pure_dir_conjugation {n : ℕ} (K s e : ℕ) (w : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Qubits (K*s+e)) (Qubits (K*s+e)) ℂ) :
    let ψ : EuclideanSpace ℂ (Qubits (K*s+e)) :=
      WithLp.toLp 2 fun z =>
        if ∀ j : Fin e, z (Fin.natAdd (K*s) j) = false then
          ∏ k : Fin K, dirAmp s w (splitReg K s (fun i => z (i.castAdd e)) k)
        else 0
    V * padDensity e (dirTensorPow s K w) * V.conjTranspose =
      vecMulVec (act V ψ).ofLp (star (act V ψ).ofLp) := by
  intro ψ
  have H (z : Qubits s) : conj (dirAmp s w z) = dirAmp s w z := by
    unfold dirAmp
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  have input_density :
      padDensity e (dirTensorPow s K w) = vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext x y
    change (if (∀ j : Fin e, x (Fin.natAdd (K*s) j) = false) ∧
        (∀ j : Fin e, y (Fin.natAdd (K*s) j) = false) then
      (∏ k : Fin K, dirAmp s w (splitReg K s (fun i => x (i.castAdd e)) k)*
        dirAmp s w (splitReg K s (fun i => y (i.castAdd e)) k)) else 0) =
      ψ x * conj (ψ y)
    by_cases hx : ∀ j : Fin e, x (Fin.natAdd (K*s) j) = false <;>
      by_cases hy : ∀ j : Fin e, y (Fin.natAdd (K*s) j) = false <;>
      simp [ψ,hx,hy,map_prod,H,Finset.prod_mul_distrib]
  rw [input_density, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,star_star]
  rfl

open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K q s : ℕ, n ≤ 2^s → (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q →
      ∀ (m : ℕ) (P : HKOT23.PureTomography (Nat.clog 2 n) m),
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        m ≤ K →
        P.HasSelectionSemantics →
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) →
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) →
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k →
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k →
        (∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 11/12 ≤ P.success u τ) →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a : ℕ) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b))
          (place : Fin (width n q a) ↪ Fin (K*s+e))
          (pp₀ : Circuit gatesRev (K*s+e)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp₀.size : ℝ) + ((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp₀.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (label : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → T)
                (weight : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → ℝ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ t, (∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
                    if label g = t then weight g else 0) = p t) ∧
                ∀ (eqv : Qubits (K*s+e) ≃
                      (({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) × Qubits (width n q a))),
                  (∀ z, (eqv z).2 = z ∘ place) →
                  (∀ z i, (eqv z).1 i = z i.1) →
                  let V := pp₀.unitary * cq.unitary (fun _ => U)
                  let Ω := V * padDensity e (dirTensorPow s K w) * V.conjTranspose
                  ∀ g i j, Ω (eqv.symm (g,i)) (eqv.symm (g,j)) = (weight g:ℂ) *
                    section5_mixed_qex_density (split n q a)
                      (fun d d' => if d = estimateBits (x (label g)) ∧ d = d' then 1 else 0) w i j := by
  obtain ⟨C',hC',k',compile⟩ := compile_allocated_pre_orientation_amplitudes C hC k
  refine ⟨C',hC',k',?_⟩
  intro n hn ε hε hε' K q s hs hq m P b τ hK hsel hm hseed hbasis hselect hpost hwidth hsuccess
  obtain ⟨e,cq,a,ι,u,place,pp₀,hun,hfw,hquery,hgate,hpp,h⟩ :=
    compile n hn ε hε hε' K q s hs hq m P hK hsel hm hseed hbasis hselect hpost hwidth hsuccess
  refine ⟨e,cq,a,ι,u,place,pp₀,hun,hfw,hquery,hgate,hpp,?_⟩
  intro w hw U hU
  obtain ⟨hunorm,hcoord,hgood,hunit,x,label,amp,hx,hweight,hamp⟩ := h w hw U hU
  refine ⟨hunorm,hcoord,hgood,hunit,x,label,fun g => Complex.normSq (amp g),hx,hweight,?_⟩
  intro eqv h₂ h₁ V Ω g i j
  let ψ : EuclideanSpace ℂ (Qubits (K*s+e)) := WithLp.toLp 2 fun z =>
    if ∀ j : Fin e, z (Fin.natAdd (K*s) j) = false then
      ∏ k : Fin K, dirAmp s w (splitReg K s (fun i => z (i.castAdd e)) k)
    else 0
  have E : Ω = vecMulVec (act V ψ).ofLp (star (act V ψ).ofLp) :=
    pure_dir_conjugation K s e w V
  change Ω (eqv.symm (g,i)) (eqv.symm (g,j)) = _
  rw [E]
  change act V ψ (eqv.symm (g,i)) * conj (act V ψ (eqv.symm (g,j))) = _
  have Hi := hamp eqv h₂ h₁ g i
  have Hj := hamp eqv h₂ h₁ g j
  change act V ψ (eqv.symm (g,i)) = _ at Hi
  change act V ψ (eqv.symm (g,j)) = _ at Hj
  rw [Hi,Hj]
  by_cases hi : ((split n q a) i).1 = estimateBits (x (label g)) <;>
    by_cases hj : ((split n q a) j).1 = estimateBits (x (label g))
  · have H : ((split n q a) i).1 = ((split n q a) j).1 := hi.trans hj.symm
    rw [if_pos hi,if_pos hj,map_mul, ← Complex.mul_conj]
    simp only [section5_mixed_qex_density,hi,hj,and_self,if_true,one_mul]
    ring
  · simp [section5_mixed_qex_density,hi,hj,Ne.symm hj]
  · simp [section5_mixed_qex_density,hi,hj,Ne.symm hi]
  · simp [section5_mixed_qex_density,hi,hj,Ne.symm hi,Ne.symm hj]
