-- Prove2me | Theorems.hex_15.hex_1a.Thm_GlobalTheory_HodgeTateGlobal_comp_phiPow
-- name    : GlobalTheory.HodgeTateGlobal.comp_phiPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:25:38.36423+00:00
-- url     : https://prove2.me/theorems/151a618b-75c8-55a2-a2f8-b161db6e5371
-- title:
--   Hodge Tate Global: comp phi Pow
-- statement:
--   The Hodge Tate Global construction uses the comp phi Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L181-L194

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HodgeTateGlobal.comp_phiPow (hp : UnramE D p) (jc : KW p →+* ℂ) (τ : Emb D p) (g : D.R.GG)
    (h : jc.comp τ = D.host.emb g) (n : ℕ) : jc.comp (phiPow D n τ) = D.host.emb (g * frobG D p ^ n) := by sorry
