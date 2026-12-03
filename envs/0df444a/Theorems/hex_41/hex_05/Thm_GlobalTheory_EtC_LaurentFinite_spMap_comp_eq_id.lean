-- Prove2me | Theorems.hex_41.hex_05.Thm_GlobalTheory_EtC_LaurentFinite_spMap_comp_eq_id
-- name    : GlobalTheory.EtC.LaurentFinite.spMap_comp_eq_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:22:06.194651+00:00
-- url     : https://prove2.me/theorems/4105dd8c-be66-54ad-874f-d6d22af18e19
-- title:
--   Laurent Finite: sp Map comp eq id
-- statement:
--   The Laurent Finite construction uses the sp Map comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L10-L13

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite

theorem GlobalTheory.EtC.LaurentFinite.spMap_comp_eq_id {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : B →+* A)
    (h : g.comp f = RingHom.id A) : spMap g ≫ spMap f = 𝟙 (sp A) := by sorry
