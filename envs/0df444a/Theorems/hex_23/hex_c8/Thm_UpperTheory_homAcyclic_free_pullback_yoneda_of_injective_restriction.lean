-- Prove2me | Theorems.hex_23.hex_c8.Thm_UpperTheory_homAcyclic_free_pullback_yoneda_of_injective_restriction
-- name    : UpperTheory.homAcyclic_free_pullback_yoneda_of_injective_restriction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:39:42.422495+00:00
-- url     : https://prove2.me/theorems/23c8da39-002b-5d59-a972-e69771f7b2d1
-- title:
--   Upper Theory: hom Acyclic free pullback yoneda of injective restriction
-- statement:
--   The Upper Theory construction uses the hom Acyclic free pullback yoneda of injective restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicFreePullbackYonedaOfInjectiveRestricti.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicFreePullbackYonedaOfInjectiveRestricti.lean#L88-L95

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_7c.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicFreePullbackYonedaOfInjectiveRestricti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc

theorem UpperTheory.homAcyclic_free_pullback_yoneda_of_injective_restriction :
    LateralTheory.KummerTheory.InjSlice → LateralTheory.EWeil.AcycPf.RestrInj → ∀ (q : ℕ) {B Y : Scheme.{0}} (p : Y ⟶ B), Good (gY p ⋙ yoneda ⋙ free (ZMod q)) := by sorry
