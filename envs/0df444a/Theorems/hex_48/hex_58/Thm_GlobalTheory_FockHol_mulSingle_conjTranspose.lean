-- Prove2me | Theorems.hex_48.hex_58.Thm_GlobalTheory_FockHol_mulSingle_conjTranspose
-- name    : GlobalTheory.FockHol.mulSingle_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:11.910482+00:00
-- url     : https://prove2.me/theorems/48582fee-9c11-53bb-9e57-f5127a91549b
-- title:
--   Fock Hol: mul Single conj Transpose
-- statement:
--   The Fock Hol construction uses the mul Single conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L150-L155

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open GlobalTheory.Dec GlobalTheory.JointHarm Formalism.REAL
variable {m : ℕ} {ε : Fin m → Bool}

theorem GlobalTheory.FockHol.mulSingle_conjTranspose {ι : Type} [DecidableEq ι] (τ τ' : ι) (g : Matrix (Fin m) (Fin m) ℂ) :
    ((Pi.mulSingle τ g : ι → Matrix (Fin m) (Fin m) ℂ) τ')ᴴ =
      (Pi.mulSingle τ gᴴ : ι → Matrix (Fin m) (Fin m) ℂ) τ' := by sorry
