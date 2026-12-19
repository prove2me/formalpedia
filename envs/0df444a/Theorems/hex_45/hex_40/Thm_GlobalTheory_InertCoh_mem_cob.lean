-- Prove2me | Theorems.hex_45.hex_40.Thm_GlobalTheory_InertCoh_mem_cob
-- name    : GlobalTheory.InertCoh.mem_cob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:57:17.343599+00:00
-- url     : https://prove2.me/theorems/45408a31-3508-5125-bb54-494e99445760
-- title:
--   Inert Coh: mem cob
-- statement:
--   The Inert Coh construction uses the mem cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoc.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoc.lean#L45-L46

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.InertCoh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.InertCoh.mem_cob {W : R2 Ω l} {c : Coef l} {I : Subgroup (G ℚ Ω)} {z : G ℚ Ω → Fin 2 → Qbar l} :
    z ∈ cob W c I ↔ ∃ v : Fin 2 → Qbar l, ∀ s ∈ I, z s = mat W s *ᵥ v - v := by sorry
