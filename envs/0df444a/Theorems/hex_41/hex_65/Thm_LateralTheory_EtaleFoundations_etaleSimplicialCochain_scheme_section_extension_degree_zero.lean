-- Prove2me | Theorems.hex_41.hex_65.Thm_LateralTheory_EtaleFoundations_etaleSimplicialCochain_scheme_section_extension_degree_zero
-- name    : LateralTheory.EtaleFoundations.etaleSimplicialCochain_scheme_section_extension_degree_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:48.452147+00:00
-- url     : https://prove2.me/theorems/4165f8bb-6617-5f6c-a211-5f6a623de116
-- title:
--   Etale Foundations: etale Simplicial Cochain scheme section extension degree zero
-- statement:
--   The Etale Foundations construction uses the etale Simplicial Cochain scheme section extension degree zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainExistsFromNaturalSections.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainExistsFromNaturalSections.lean#L22-L23

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e1.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleSchemeGlobalSectionCohomologyClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etaleSimplicialCochain_scheme_section_extension_degree_zero {R : Type} [CommRing R] (X : Scheme.{0}) (I : Cx R) (n : ℤ) (z : Sec (I.X n) X) (h : -((0:ℕ) : ℤ) + n = n)
    (U : Scheme.{0}) (x : Sx (sch.obj X) 0 U) : a0 X I n z 0 n h U x = Sec.res (x : U ⟶ X) z := by sorry
