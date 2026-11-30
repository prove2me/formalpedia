-- Prove2me | Theorems.hex_3e.hex_a4.Thm_GlobalTheory_OscGauss_pderiv_inr_gaussPoly
-- name    : GlobalTheory.OscGauss.pderiv_inr_gaussPoly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:24:01.491955+00:00
-- url     : https://prove2.me/theorems/3ea42249-98ed-4f92-af03-649ab1fafde8
-- title:
--   Osc Gauss: pderiv inr gauss Poly
-- statement:
--   The Osc Gauss construction uses the pderiv inr gauss Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussianVectorAnnihilatorEquations.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussianVectorAnnihilatorEquations.lean#L88-L94

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss
variable {P Q : ℕ}

theorem GlobalTheory.OscGauss.pderiv_inr_gaussPoly (A : Matrix (Fin P) (Fin Q) ℂ) (x : Ix P Q → ℂ) (j : Fin Q) :
    MvPolynomial.pderiv (Sum.inr j) (gaussPoly A x) =
      MvPolynomial.C (x (Sum.inr j)) + ∑ i, MvPolynomial.C (A i j) * MvPolynomial.X (Sum.inl i) := by sorry
