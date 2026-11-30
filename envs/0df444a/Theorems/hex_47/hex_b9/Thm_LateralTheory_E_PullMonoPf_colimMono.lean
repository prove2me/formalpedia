-- Prove2me | Theorems.hex_47.hex_b9.Thm_LateralTheory_E_PullMonoPf_colimMono
-- name    : LateralTheory.E.PullMonoPf.colimMono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:29.994867+00:00
-- url     : https://prove2.me/theorems/47b9f04a-0fb9-5f5e-904d-b75e4a565354
-- title:
--   Pull Mono Pf: colim Mono
-- statement:
--   The Pull Mono Pf construction uses the colim Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L61-L74

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})

theorem LateralTheory.E.PullMonoPf.colimMono {S : Type 1} [Ring S] {F F' : KK (X := X) V ⥤ ModuleCat.{1} S} [HasColimit F] [HasColimit F']
    (φ : F ⟶ F') [Mono φ] : Mono (colimMap φ) := by sorry
