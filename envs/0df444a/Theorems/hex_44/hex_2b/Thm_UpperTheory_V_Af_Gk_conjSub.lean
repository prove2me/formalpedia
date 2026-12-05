-- Prove2me | Theorems.hex_44.hex_2b.Thm_UpperTheory_V_Af_Gk_conjSub
-- name    : UpperTheory.V.Af.Gk.conjSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:20.534324+00:00
-- url     : https://prove2.me/theorems/442ba2b6-7013-59bb-8600-3d595658e73a
-- title:
--   Gk: conj Sub
-- statement:
--   The Gk construction uses the conj Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/ConjSub.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/ConjSub.lean#L31-L34

import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_52.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjCusp
import Definitions.hex_b2.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host UpperTheory.V UpperTheory.V.TR UpperTheory.V.Af.Gk
noncomputable section

theorem UpperTheory.V.Af.Gk.conjSub :
    UpperTheory.V.Af.Gk.ConjSub := by sorry
