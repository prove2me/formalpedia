-- Prove2me | Theorems.hex_17.hex_51.Thm_GlobalTheory_KA_TameUnr_exists_cob_of_limit
-- name    : GlobalTheory.KA.TameUnr.exists_cob_of_limit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:56:29.416979+00:00
-- url     : https://prove2.me/theorems/17513bac-27d2-50df-af93-fe3d3dc1206a
-- title:
--   Tame Unr: exists cob of limit
-- statement:
--   The Tame Unr construction uses the exists cob of limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L77-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L77-L115

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Definitions.hex_17.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameShapiroSystemLimitUnramifiedAwayFromL
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameUnr
open GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.TameUnr.exists_cob_of_limit {l : ℕ} [Fact l.Prime] {ι : Type} (M : ι → Matrix (Fin 2) (Fin 2) (Qbar l))
    (f : ι → Fin 2 → Qbar l) (P : ℕ → Fin 2 → Qbar l)
    (h : ∀ r s i, ‖f s i - (M s *ᵥ P r - P r) i‖ ≤ ‖((l : ℕ) : Qbar l) ^ r‖) : ∃ v, ∀ s, f s = M s *ᵥ v - v := by sorry
