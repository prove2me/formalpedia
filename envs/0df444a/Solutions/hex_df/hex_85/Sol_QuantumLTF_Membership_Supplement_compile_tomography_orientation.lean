-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_tomography_orientation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T18:01:04.31105+00:00
-- url     : https://prove2.me/submissions/a75aa059-a0c9-4a74-aace-629b320c9793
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
import Theorems.hex_d0.hex_4b.Thm_QuantumLTF_Membership_Supplement_compile_tomography_orientation_output_law
import Theorems.hex_ab.hex_78.Thm_QuantumLTF_Membership_Supplement_finite_tomography_orientation_probability
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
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
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
          ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
            (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
            open Classical in
            probMixed (pp.unitary * cq.unitary fun _ => U) (padDensity e (dirTensorPow s K w))
              (fun z =>
                let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov i) fo z
                v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε) ≥ 73 / 96 := by

  classical
  obtain ⟨C,c,hC,hc,C',hC',K',hlayout⟩ :=
    compile_tomography_orientation_output_law engine
  refine ⟨C,c,hC,hc,C',hC',K',?_⟩
  intro n hn ε hε hε' K hK q hq s hs
  obtain ⟨e,cq,pp,ℓo,fo,ov,hunc,hfwd,hqueries,hgates,hpost,b,m,P,ι,u,hgrid,hlaw⟩ :=
    hlayout n hn ε hε hε' K hK q hq s hs
  refine ⟨e,cq,pp,ℓo,fo,ov,hunc,hfwd,hqueries,hgates,hpost,?_⟩
  intro w hw U hU
  obtain ⟨hu,hreal,htomo,hunit,hpush⟩ := hlaw w hw U hU
  refine ⟨hunit,?_⟩
  let E (v : EuclideanSpace ℝ (Fin n)) : Prop := v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε
  change probMixed (pp.unitary * cq.unitary (fun _ => U)) (padDensity e (dirTensorPow s K w))
    (fun z => E (WithLp.toLp 2 fun i => readFp (ov i) fo z)) ≥ 73/96
  have hprob := finite_tomography_orientation_probability P ι w hw (u w) hu hreal
    (by omega) hgrid ε hε hε' htomo
  have heq := hpush E
  have transport (a b : ℝ) (he : a = b) (hb : (73:ℝ)/96 ≤ b) : (73:ℝ)/96 ≤ a :=
    he.symm ▸ hb
  have hbound := transport _ _ heq (by
    dsimp only [E, NormedSpace.normalize] at hprob ⊢
    first
    | exact hprob
    | convert hprob using 1
      apply Finset.sum_congr rfl
      intro t _
      rcases t with ⟨r,x,z⟩
      apply Finset.sum_congr rfl
      intro zz _
      split_ifs <;> rfl)
  first
  | exact hbound
  | unfold probMixed at hbound ⊢
    convert hbound using 2
    congr 1
