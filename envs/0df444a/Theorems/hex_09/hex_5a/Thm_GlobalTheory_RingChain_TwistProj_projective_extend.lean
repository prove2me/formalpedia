-- Prove2me | Theorems.hex_09.hex_5a.Thm_GlobalTheory_RingChain_TwistProj_projective_extend
-- name    : GlobalTheory.RingChain.TwistProj.projective_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:38.81605+00:00
-- url     : https://prove2.me/theorems/095aafba-103d-5d19-bac6-4eb3e667c5d3
-- title:
--   Twist Proj: projective extend
-- statement:
--   The Twist Proj construction uses the projective extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLiftOfReduction.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLiftOfReduction.lean#L45-L48

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_f5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.TwistProj

theorem GlobalTheory.RingChain.TwistProj.projective_extend {R S : Type} [CommRing R] [CommRing S] (s : R →+* S) (P : Type) [AddCommGroup P] [Module R P]
    [Module.Projective R P] : Module.Projective S ((ModuleCat.extendScalars s).obj (ModuleCat.of R P)) := by sorry
