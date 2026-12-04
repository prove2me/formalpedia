-- Prove2me | Theorems.hex_30.hex_30.Thm_Formalism_MainNotions_Inhab_fval_zero_of_tw
-- name    : Formalism.MainNotions.Inhab.fval_zero_of_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:42:59.306286+00:00
-- url     : https://prove2.me/theorems/30307141-8383-5127-b3b6-ceb77bccb54a
-- title:
--   Inhab: fval zero of tw
-- statement:
--   The Inhab construction uses the fval zero of tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmTie.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmTie.lean#L35-L47

import Definitions.hex_71.hex_35.Def_Formalism_SharpRestriction_InertJacobiLevels_SecondTorsionCardPos
import Definitions.hex_93.hex_8f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmErr
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
import Definitions.hex_0d.hex_0f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField

theorem Formalism.MainNotions.Inhab.fval_zero_of_tw {D : D7} {sc : Scale}
    (h : ∀ w, (((D.what₂.places.resChar w : ℕ) : ℝ) ≤ sc.X'' D.R.n ∨
      D.what₂.places.resChar w ∈ ({D.host.d, D.host.g 0, D.host.g 1} : Finset ℕ)) → D.what₂.muAt w ≠ D.what₂.mu0)
    (w : D.what₂.places.Pl) (hw : D.what₂.muAt w = D.what₂.mu0) (L : SizeData₂ D) (hL : L.sc = sc) (j : ℕ) : Fval L j w = 0 := by sorry
