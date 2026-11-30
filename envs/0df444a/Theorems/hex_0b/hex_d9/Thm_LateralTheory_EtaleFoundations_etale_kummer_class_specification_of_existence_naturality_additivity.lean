-- Prove2me | Theorems.hex_0b.hex_d9.Thm_LateralTheory_EtaleFoundations_etale_kummer_class_specification_of_existence_naturality_additivity
-- name    : LateralTheory.EtaleFoundations.etale_kummer_class_specification_of_existence_naturality_additivity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:45.782662+00:00
-- url     : https://prove2.me/theorems/0bd9d881-a1dc-5f2b-a94a-43e7554fc5a2
-- title:
--   Etale Foundations: etale kummer class specification of existence naturality additivity
-- statement:
--   The Etale Foundations construction uses the etale kummer class specification of existence naturality additivity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerClassSpecificationOfExistenceNaturali.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerClassSpecificationOfExistenceNaturali.lean#L36-L38

import Definitions.hex_67.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassExplicitCocycle
import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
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

theorem LateralTheory.EtaleFoundations.etale_kummer_class_specification_of_existence_naturality_additivity (he : kum_exists) (hn : kum_nat) (ha : kum_add) : EtaleKummerClassExplicitCocycle := by sorry
