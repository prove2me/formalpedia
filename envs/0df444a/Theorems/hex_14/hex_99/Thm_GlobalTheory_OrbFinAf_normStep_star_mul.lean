-- Prove2me | Theorems.hex_14.hex_99.Thm_GlobalTheory_OrbFinAf_normStep_star_mul
-- name    : GlobalTheory.OrbFinAf.normStep_star_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:30.176194+00:00
-- url     : https://prove2.me/theorems/149943f7-f295-57e8-8d59-dcfe329760cb
-- title:
--   Orb Fin Af: norm Step star mul
-- statement:
--   The Orb Fin Af construction uses the norm Step star mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormStepIntegrality.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormStepIntegrality.lean#L39-L41

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_83.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianNormLift
import Definitions.hex_ae.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidueStatement
import Definitions.hex_0a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormStepIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.OrbFinAf
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.normStep_star_mul (G : HTGroup p) (R : Type) [CommRing R] [Algebra ℚ R] (y z : R ⊗[ℚ] G.C) :
    (starT G.star R (y * z)).unop = (starT G.star R z).unop * (starT G.star R y).unop := by sorry
