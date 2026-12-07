-- Prove2me | Theorems.hex_27.hex_34.Thm_UpperTheory_V_GradeZeroInterpolatingElement_exists_third_index_linked_pair
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.exists_third_index_linked_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:38.619149+00:00
-- url     : https://prove2.me/theorems/2734d1ec-21a0-55e7-ab54-6d0c39b504f4
-- title:
--   Grade Zero Interpolating Element: exists third index linked pair
-- statement:
--   The Grade Zero Interpolating Element construction uses the exists third index linked pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsThirdIndexLinkedPair.lean#L306-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsThirdIndexLinkedPair.lean#L306-L348

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_92.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GeAlgTop
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_34.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_XvanExt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocVanP
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_8d.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OrdFlag
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_d2.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsThirdIndexLinkedPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.exists_third_index_linked_pair :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → Loc.LocalPublishedTheorems → ∀ r, D.EPt r → ∀ i j, lamW i ≠ lamW j → Ge r i j → Ge r j i → ∃ k, k ≠ i ∧ k ≠ j ∧ Ge r i k ∧ Ge r k i := by sorry
