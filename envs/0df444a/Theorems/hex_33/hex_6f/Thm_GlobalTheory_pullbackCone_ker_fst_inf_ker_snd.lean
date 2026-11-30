-- Prove2me | Theorems.hex_33.hex_6f.Thm_GlobalTheory_pullbackCone_ker_fst_inf_ker_snd
-- name    : GlobalTheory.pullbackCone_ker_fst_inf_ker_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:51.952247+00:00
-- url     : https://prove2.me/theorems/336f77f4-71be-4467-a731-2688489c383c
-- title:
--   Global Theory: pullback Cone ker fst inf ker snd
-- statement:
--   The Global Theory construction uses the pullback Cone ker fst inf ker snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackConeFstSndRingNilpotent.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackConeFstSndRingNilpotent.lean#L8-L15

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory

theorem GlobalTheory.pullbackCone_ker_fst_inf_ker_snd {A B C : CommRingCat.{0}} (f : A ⟶ C) (g : B ⟶ C) :
    RingHom.ker (CommRingCat.pullbackCone f g).fst.hom ⊓
      RingHom.ker (CommRingCat.pullbackCone f g).snd.hom = ⊥ := by sorry
