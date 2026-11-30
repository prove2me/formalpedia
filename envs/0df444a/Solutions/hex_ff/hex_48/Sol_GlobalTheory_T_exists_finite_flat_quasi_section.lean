-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_flat_quasi_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:25:54.925161+00:00
-- url     : https://prove2.me/submissions/399a3af5-c8f1-420e-a6da-0741a2339fb2

import Mathlib
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSection
import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSectionStatement
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_exists_finite_flat_spec_of_quasiFinite_of_henselian
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] [HenselianLocalRing S] (Y : Scheme.{0}) (f : Y ⟶ Spec (.of S)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] [Flat f], (∃ y : Y, f y = IsLocalRing.closedPoint S) → ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A), Module.Finite S A ∧ Module.Flat S A ∧ Nontrivial A ∧ ∃ h : Spec (.of A) ⟶ Y, h ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
  first | exact @GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian | exact GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian | (intros; apply GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian <;> assumption)
end _root_.GlobalTheory.T
