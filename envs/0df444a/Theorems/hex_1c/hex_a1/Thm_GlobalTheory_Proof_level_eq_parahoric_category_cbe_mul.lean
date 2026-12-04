-- Prove2me | Theorems.hex_1c.hex_a1.Thm_GlobalTheory_Proof_level_eq_parahoric_category_cbe_mul
-- name    : GlobalTheory.Proof.level_eq_parahoric_category.cbe_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:10.31418+00:00
-- url     : https://prove2.me/theorems/1ca1282c-383f-5d25-8186-91fa625a35c1
-- title:
--   level eq parahoric category: cbe mul
-- statement:
--   The level eq parahoric category construction uses the cbe mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelEqParahoricCategory.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelEqParahoricCategory.lean#L12-L20

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelEqParahoricCategory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.level_eq_parahoric_category

theorem GlobalTheory.Proof.level_eq_parahoric_category.cbe_mul {k : Type} [CommRing k] {n c : ℕ} (J : Subgroup ((Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)))
    {ρ h r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hρ : ρ ∈ Loc.R1 k n c) (hr : r ∈ Loc.Cbe J (ρ * h)) :
    ρ⁻¹ * r * ρ ∈ Loc.Cbe J h := by sorry
