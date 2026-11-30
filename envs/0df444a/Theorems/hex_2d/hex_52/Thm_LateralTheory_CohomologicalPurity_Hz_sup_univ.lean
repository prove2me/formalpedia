-- Prove2me | Theorems.hex_2d.hex_52.Thm_LateralTheory_CohomologicalPurity_Hz_sup_univ
-- name    : LateralTheory.CohomologicalPurity.Hz.sup_univ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:11.22753+00:00
-- url     : https://prove2.me/theorems/2d52cd06-aebf-53c8-8444-d3676e4daefe
-- title:
--   Hz: sup univ
-- statement:
--   The Hz construction uses the sup univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L64-L94

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)

theorem LateralTheory.CohomologicalPurity.Hz.sup_univ (hu : Univ (algebraMap A S) I) (hu' : Univ (algebraMap A S') I) :
    Univ (algebraMap A (S ⊗[A] S')) I := by sorry
