-- Prove2me | Theorems.hex_24.hex_d3.Thm_LateralTheory_CohomologicalPurity_GysinPf_mono_opn
-- name    : LateralTheory.CohomologicalPurity.GysinPf.mono_opn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:40.48187+00:00
-- url     : https://prove2.me/theorems/24d336f2-c604-5826-95ab-7ad57e376be1
-- title:
--   Gysin Pf: mono opn
-- statement:
--   The Gysin Pf construction uses the mono opn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L24-L28

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.GysinPf

theorem LateralTheory.CohomologicalPurity.GysinPf.mono_opn {X : Scheme.{0}} (U : X.Opens) : Mono (opn U).hom := by sorry
