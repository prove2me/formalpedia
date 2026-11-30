-- Prove2me | Theorems.hex_21.hex_c5.Thm_GlobalTheory_EtC_MonoEpi_epi_iff_loc
-- name    : GlobalTheory.EtC.MonoEpi.epi_iff_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:40.231655+00:00
-- url     : https://prove2.me/theorems/21c587a4-98b5-5fd6-bee7-9fa8a48b727a
-- title:
--   Mono Epi: epi iff loc
-- statement:
--   The Mono Epi construction uses the epi iff loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L52-L64

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MonoEpi
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.MonoEpi.epi_iff_loc {F G : Shv R} (φ : F ⟶ G) :
    Epi φ ↔ ∀ U (b : Sec G U), Loc U fun V g => ∃ a : Sec F V, Sec.map φ a = Sec.res g b := by sorry
