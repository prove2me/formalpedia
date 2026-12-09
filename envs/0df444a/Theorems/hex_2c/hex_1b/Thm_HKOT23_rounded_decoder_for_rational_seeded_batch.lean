-- Prove2me | Theorems.hex_2c.hex_1b.Thm_HKOT23_rounded_decoder_for_rational_seeded_batch
-- name    : HKOT23.rounded_decoder_for_rational_seeded_batch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T12:12:59.437685+00:00
-- url     : https://prove2.me/theorems/2c1bdd7d-abdc-564f-a9e8-333e997d98a9
-- title:
--   Reversible HKOT rounded decoder from a rational gate table
-- statement:
--   Given exact Gaussian-integer numerators for a fixed gate table and the seed wires selecting each successive move, construct a polynomial-size reversible decoder. It computes the rounded empirical Hermitian matrix and returns a maximum-norm powered column on signed fixed-point wires. The circuit and its correctness are conditional on the rational word representation and do not require any Haar moment property.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, exact binary implementation.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
open scoped ENNReal

open Classical in
theorem HKOT23.rounded_decoder_for_rational_seeded_batch
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∃ k' : ℕ, k ≤ k' ∧
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∀ (m : ℕ) (P : PureTomography b m) (h : ℕ)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
        (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
        (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
        (num : Qubits h₀ → Section5IntegerMatrix (2^b)),
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (∃ hbatch : ℕ, m = 2^hbatch) →
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) →
        (2:ℝ)^h₀ ≤ C*(b+1)^k →
        (∀ w, (num w).Bounded 5) →
        (∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
          ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))).toRational.toComplex) →
        ∃ (workspace width fractionalBits : ℕ) (post : Circuit gatesRev (P.seedBits+m*b+workspace))
          (realWires imagWires : Qubits b → Fin width ↪ Fin (P.seedBits+m*b+workspace)),
          let Q : PureTomography b m :=
            ⟨P.seedBits, P.basisCircuit, P.selectionAncillas, P.selection, workspace,
              post, width, fractionalBits, realWires, imagWires⟩
          (Q.post.size : ℝ) ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (Q.width : ℝ)+(Q.fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
          let d : ℕ := 2^b
          let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
          let Z := Qubits (P.seedBits+m*b+workspace)
          let r0 := Real.sqrt τ/2000
          ∃ (kpow : ℕ) (A : Z → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
            (jmax : Z → Fin d) (valid : Z → Prop)
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
            (∀ z, valid z → IsSelfAdjoint (A z) ∧
              (∀ i, ‖((A z)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
                ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
              ‖F (Q.rawEstimate z) - ((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖ ≤
                (Real.sqrt τ/48) * ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
              let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
              MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
              ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                ∃ z : Z, valid z ∧ Complex.normSq (Q.post.unitary z (Q.input r x)) = 1 ∧
                  ‖A z - rankOne ℂ (F u) (F u)‖ =
                    ‖B - rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by sorry
