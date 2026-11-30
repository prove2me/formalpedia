-- Prove2me | Theorems.hex_22.hex_09.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_sub
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:11.280856+00:00
-- url     : https://prove2.me/theorems/2209180f-c3a1-4bf6-9688-76295aac0fe2
-- title:
--   LGen K: cj sub
-- statement:
--   The LGen K construction uses the cj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L95-L96

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_sub {m p : Type} (M N : Matrix m p R) : cj s (M - N) = cj s M - cj s N := by sorry
