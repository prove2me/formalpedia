-- Prove2me | Theorems.hex_35.hex_e3.Thm_GlobalTheory_SubQuotDelHol_conn_flat
-- name    : GlobalTheory.SubQuotDelHol.conn_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:07.399818+00:00
-- url     : https://prove2.me/theorems/35e3802d-76ef-5315-bcc2-09e91a09f7ea
-- title:
--   Sub Quot Del Hol: conn flat
-- statement:
--   The Sub Quot Del Hol construction uses the conn flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovDelHolExtensionZero.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovDelHolExtensionZero.lean#L19-L35

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CurvSubQuotTautPairGram
import Definitions.hex_73.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDerivChernConnectionInverseSymmetricG
import Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotDelHol
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

theorem GlobalTheory.SubQuotDelHol.conn_flat {n : Type*} [Fintype n] [DecidableEq n] {H : V → Matrix n n ℂ} {z : V}
    (h2 : MContDiffAt 2 H z) (hu : IsUnit (H z).det) (ξ₁ ξ₂ : V) :
    mdel (fun x => conn H x ξ₂) z ξ₁ - mdel (fun x => conn H x ξ₁) z ξ₂ +
      conn H z ξ₁ * conn H z ξ₂ - conn H z ξ₂ * conn H z ξ₁ = 0 := by sorry
