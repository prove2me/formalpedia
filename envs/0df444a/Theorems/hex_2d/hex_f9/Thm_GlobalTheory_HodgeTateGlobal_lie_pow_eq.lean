-- Prove2me | Theorems.hex_2d.hex_f9.Thm_GlobalTheory_HodgeTateGlobal_lie_pow_eq
-- name    : GlobalTheory.HodgeTateGlobal.lie_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:34.682987+00:00
-- url     : https://prove2.me/theorems/2df9847e-f82a-5c25-ba67-a0f140892266
-- title:
--   Hodge Tate Global: lie pow eq
-- statement:
--   The Hodge Tate Global construction uses the lie pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L222-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L222-L233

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
variable {D : D7} {XD : DivX D} (T : Loc D XD) {S : letI := D.host.cmStar; HSpace D.host.E} {κ : XD.Lev}
  (hS : HidaSetting D XD S κ) {p : ℕ} [Fact p.Prime] (la : XD.PlP p) (z : XD.Mp S κ p la)
include hS

theorem GlobalTheory.HodgeTateGlobal.lie_pow_eq (τ : Emb D p) (σ : EmbC D) (h : (XD.jC p la).comp τ = D.host.emb (toGG D σ)) (k : ℕ) :
    ∑ l, (md XD S κ p la z).Z.c1 (((md XD S κ p la z).lie τ).x l) ^ k =
      evC (md XD S κ p la z) (T.rt S κ p la z) (liePow (XD.shv S κ).j k σ) := by sorry
