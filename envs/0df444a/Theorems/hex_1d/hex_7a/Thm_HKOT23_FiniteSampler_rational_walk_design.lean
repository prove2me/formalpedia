-- Prove2me | Theorems.hex_1d.hex_7a.Thm_HKOT23_FiniteSampler_rational_walk_design
-- name    : HKOT23.FiniteSampler.rational_walk_design
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:37:35.755547+00:00
-- url     : https://prove2.me/theorems/1d7a5e6b-51de-530b-a5fb-b954333c0b19
-- title:
--   Finite rational local walk at the HKOT moment accuracy
-- statement:
--   Give a uniform finite rational local walk with inverse-polynomial single-step gap and the length needed for the HKOT moment accuracy. Certify the exact Gaussian-integer products.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

open Classical in
theorem HKOT23.FiniteSampler.rational_walk_design :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      let d : ℕ := 2^b
      let r₀ := Real.sqrt τ/2000
      let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
      ∃ (m L h₀ : ℕ) (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ)
        (num : Qubits h₀ → Section5IntegerMatrix d)
        (H : IncoherentPurity.Adaptive.HaarBasis d)
        (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
        (V : Qubits (L*h₀) → Matrix.unitaryGroup (Fin d) ℂ),
        (m:ℝ) ≤ C*(d:ℝ)/τ ∧
        (∃ hbatch : ℕ, m = 2^hbatch) ∧
        IsProbabilityMeasure μ ∧ 0 < m ∧
        16*145920*(204*(d:ℝ))/r₀^2 ≤ (m:ℝ) ∧
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) ∧
        (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
        (∀ w, (num w).Bounded 5) ∧
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) ∧
        (∀ s : ℕ, s ≤ 2*p →
          let lam := (((1/(d:ℝ)^100)/2)*r₀^(2*p))/
            (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
          ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
        μ = (Fintype.card (Qubits (L*h₀)):ℝ≥0∞)⁻¹ • ∑ r : Qubits (L*h₀), Measure.dirac (V r) ∧
        ∀ r,
          let block (t : Fin L) := fun i : Fin h₀ => r (finProdFinEquiv (t,i))
          (V r).val =
            Matrix.reindex (bitsEquivFin b) (bitsEquivFin b)
              (List.ofFn (fun t : Fin L => (g (block t)).val)).reverse.prod ∧
          (V r).val = ((5:ℂ)^L)⁻¹ •
            ((List.ofFn (fun t : Fin L => num (block t))).foldl
              (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by sorry
