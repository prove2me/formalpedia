-- Prove2me | Theorems.hex_36.hex_a4.Thm_LateralTheory_CohomologicalPurity_NbPf_psi_comp
-- name    : LateralTheory.CohomologicalPurity.NbPf.psi_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:40.23506+00:00
-- url     : https://prove2.me/theorems/36a412e0-8d87-53da-bfaa-6fdfe2df9a68
-- title:
--   Nb Pf: psi comp
-- statement:
--   The Nb Pf construction uses the psi comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L14-L18

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.NbPf
variable {A B : Type} [CommRing A] [CommRing B]

theorem LateralTheory.CohomologicalPurity.NbPf.psi_comp (φ : A →+* B) (I : Ideal A) (hb) : (psi φ I hb).comp φ = Ideal.Quotient.mk I := by sorry
