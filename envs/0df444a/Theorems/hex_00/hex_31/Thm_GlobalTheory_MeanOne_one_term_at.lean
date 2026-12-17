-- Prove2me | Theorems.hex_00.hex_31.Thm_GlobalTheory_MeanOne_one_term_at
-- name    : GlobalTheory.MeanOne.one_term_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:53.536479+00:00
-- url     : https://prove2.me/theorems/0031927a-f9c8-52d6-8e8e-a7a9ada68091
-- title:
--   Mean One: one term at
-- statement:
--   The Mean One construction uses the one term at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqualitySlopeMean.lean#L20-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqualitySlopeMean.lean#L20-L58

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne
open GlobalTheory.LatChange

theorem GlobalTheory.MeanOne.one_term_at (D : D7) (Y : ShimX D.what₂.Tau) (h3 : DeRhamMinusHodgeTateGoodPrimesAt Y) (ht : DeRhamHodgeTateDifferenceKilledAt Y) (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (hp : p.Prime)
    (hd : ¬ p ∣ 2 * dE D) (hl : p ∉ Y.lev) (τ : D.what₂.Tau) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ Y.N)
    (Q : Pol D.what₂.Tau Y.N) (hQ : Q.IsHomogeneous (dimY Y + 1 - k)) :
    Y.arDeg (Sx.erase p) R (pSum τ k * Q) - Y.arDeg (insert p Sx) R (pSum τ k * Q) =
      Real.log p * ((Nat.factorial k : ℝ) * ∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) * Q)) -
        Real.log p / ((p : ℝ) - 1) * ((k : ℝ) * Y.chern (pLow Y.j τ (k - 1) * Q)) := by sorry
