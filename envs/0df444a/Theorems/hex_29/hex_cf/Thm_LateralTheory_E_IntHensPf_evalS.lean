-- Prove2me | Theorems.hex_29.hex_cf.Thm_LateralTheory_E_IntHensPf_evalS
-- name    : LateralTheory.E.IntHensPf.evalS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:54.807137+00:00
-- url     : https://prove2.me/theorems/29cf54c1-e3c0-5751-8abc-9c27d933205f
-- title:
--   Int Hens Pf: eval S
-- statement:
--   The Int Hens Pf construction uses the eval S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L28-L30

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_08.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_IntHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.IntHensPf

theorem LateralTheory.E.IntHensPf.evalS (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (S : Subalgebra A B) (p : S[X]) (y : S) :
    ((p.eval y : S) : B) = (p.map S.val.toRingHom).eval (y : B) := by sorry
