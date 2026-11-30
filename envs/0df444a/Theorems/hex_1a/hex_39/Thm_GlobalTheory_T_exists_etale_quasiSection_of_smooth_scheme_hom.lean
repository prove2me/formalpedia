-- Prove2me | Theorems.hex_1a.hex_39.Thm_GlobalTheory_T_exists_etale_quasiSection_of_smooth_scheme_hom
-- name    : GlobalTheory.T.exists_etale_quasiSection_of_smooth_scheme_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:02.253131+00:00
-- url     : https://prove2.me/theorems/1a397d55-8358-5a49-9140-190ed6d91275
-- title:
--   T: exists etale quasi Section of smooth scheme hom
-- statement:
--   The T construction uses the exists etale quasi Section of smooth scheme hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleQuasiSectionOfSmoothSchemeHomStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleQuasiSectionOfSmoothSchemeHomStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleQuasiSectionOfSmoothSchemeHom
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleQuasiSectionOfSmoothSchemeHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_etale_quasiSection_of_smooth_scheme_hom : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] (x : X), x ∈ Set.range f → ∃ (V : Scheme.{0}) (s : V ⟶ Y), Etale (s ≫ f) ∧ x ∈ Set.range (s ≫ f) := by sorry
