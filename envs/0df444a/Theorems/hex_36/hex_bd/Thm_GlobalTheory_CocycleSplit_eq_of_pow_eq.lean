-- Prove2me | Theorems.hex_36.hex_bd.Thm_GlobalTheory_CocycleSplit_eq_of_pow_eq
-- name    : GlobalTheory.CocycleSplit.eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:07.861893+00:00
-- url     : https://prove2.me/theorems/36bdb11a-bab2-4d68-9176-09a1e5081143
-- title:
--   Cocycle Split: eq of pow eq
-- statement:
--   The Cocycle Split construction uses the eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfTwistedBasis.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfTwistedBasis.lean#L31-L36

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_72.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfTwistedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleSplit
variable {B : Type} [CommRing B] {I : Ideal B}

theorem GlobalTheory.CocycleSplit.eq_of_pow_eq (hI : I ^ 2 = ⊥) {N : ℕ} (hN : IsUnit (N : B)) {u v : B} (hu : u - 1 ∈ I)
    (hv : v - 1 ∈ I) (h : u ^ N = v ^ N) : u = v := by sorry
