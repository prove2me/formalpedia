-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_tomography_orientation_output_law
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:21:54.879281+00:00
-- url     : https://prove2.me/submissions/a59929fb-d250-4e5b-87ee-7ef49bef8fae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
import Theorems.hex_27.hex_54.Thm_QuantumLTF_Membership_Supplement_compile_tomography_before_orientation
import Theorems.hex_1e.hex_10.Thm_Section5OrientationLayout_canonical_mixed_orientation_output_law
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement

open Section5OrientationLayout
open Classical in
theorem solution
    (engine : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ m : ℕ, ∃ P : HKOT23.PureTomography b m,
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
          1-((2:ℝ)^b)⁻¹^100 ≤ P.success u τ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K : ℕ, C * n / ε ^ 2 ≤ K → ∀ q : ℕ, c * (n : ℝ) ^ 2 / ε ^ 2 ≤ 2 ^ q →
      ∀ s : ℕ, n ≤ 2 ^ s →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (pp : Circuit gatesRev (K * s + e)) (ℓo fo : ℕ) (ov : Fin n → (Fin ℓo ↪ Fin (K * s + e))),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp.size : ℝ) ≤ C' * (n / ε) ^ K' ∧
          ∃ (b m : ℕ) (P : HKOT23.PureTomography b m) (ι : Fin n ↪ Qubits b)
            (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b)),
          (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
          ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
            ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
            (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
            ∀ E : EuclideanSpace ℝ (Fin n) → Prop,
              probMixed (pp.unitary * cq.unitary (fun _ => U)) (padDensity e (dirTensorPow s K w))
                (fun z => E (WithLp.toLp 2 fun i => readFp (ov i) fo z)) =
              ∑ t : Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace),
                ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
                let a := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                  EuclideanSpace ℝ (Fin n))
                let b' := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                  EuclideanSpace ℝ (Fin n))
                let r := if ‖b'‖ ≤ ‖a‖ then a else b'
                if E (section5_oriented_direction w r z) then
                  ((Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                    (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                    Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))) *
                    section5_three_qex_weight n q z
                else 0 := by
  classical
  obtain ⟨C,c,hC,hc,C',hC',K',hlayout⟩ := compile_tomography_before_orientation engine
  refine ⟨C,c,hC,hc,C',hC',K',?_⟩
  intro n hn ε hε hε' K hK q hq s hs
  obtain ⟨e,cq,a,b,m,P,ι,u,hunc,hfwd,hqueries,hgates,hgrid,hlift⟩ :=
    hlayout n hn ε hε hε' K hK q hq s hs
  obtain ⟨oc,hoc,hout⟩ := canonical_mixed_orientation_output_law n q a P.fractionalBits
    (by omega) hgrid
  obtain ⟨pp,ℓo,fo,ov,hsize,hp⟩ := hlift oc hoc
  refine ⟨e,cq,pp,ℓo,fo,ov,hunc,hfwd,hqueries,hgates,hsize,b,m,P,ι,u,hgrid,?_⟩
  intro w hw U hU
  obtain ⟨hu,hreal,htomo,hu',x,σ,hx,hdiag,hpush⟩ := hp w hw U hU
  refine ⟨hu,hreal,htomo,hu',?_⟩
  intro E
  let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
  let p : T → ℝ := fun t =>
    (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
    (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
    Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
  have hlaw := hout x p σ hdiag w E
  calc
    _ = probMixed oc.unitary (section5_mixed_qex_density (split n q a) σ w)
          (fun z => E (readout P.fractionalBits z)) := by
      first
      | exact hpush E
      | unfold probMixed at *
        convert hpush E using 2 <;> congr 1
    _ = _ := by
      first
      | rw [hlaw]
      | unfold probMixed at hlaw ⊢
        rw [hlaw]
      apply Finset.sum_congr rfl
      intro t _
      simp only [hx t,p]
