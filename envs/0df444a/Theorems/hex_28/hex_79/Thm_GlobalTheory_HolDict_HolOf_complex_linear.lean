-- Prove2me | Theorems.hex_28.hex_79.Thm_GlobalTheory_HolDict_HolOf_complex_linear
-- name    : GlobalTheory.HolDict.HolOf.complex_linear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:51:57.279815+00:00
-- url     : https://prove2.me/theorems/287917ec-cc5d-58ce-859c-103fcfefe128
-- title:
--   Hol Of: complex linear
-- statement:
--   The Hol Of construction uses the complex linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeOfSmoothBorelKilled.lean#L101-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeOfSmoothBorelKilled.lean#L101-L166

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagOfUpTOfPreserves
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeOfSmoothBorelKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolOf
open TorusLaw
variable {n : ℕ}

theorem GlobalTheory.HolDict.HolOf.complex_linear {H x : Mt n} {q : ℕ} (h : OrthFr H q x) (L : Mt n →ₗ[ℝ] ℂ) (d : Fin n → ℂ)
    (hK : ∀ a c, a ≤ c → ∀ Z, Z = x * Matrix.single a c 1 * x⁻¹ →
      L ((1 / 2 : ℂ) • (Z + conjH H Z)) + Complex.I * L ((1 / (2 * Complex.I)) • (Z - conjH H Z)) = if a = c then d a else 0)
    (hB : ∀ B : Mt n, (∀ a c, c < a → B a c = 0) → L (x * B * x⁻¹) = ∑ a, B a a * d a) (z : ℂ) (Z : Mt n) :
    L (z • Z) = z * L Z := by sorry
