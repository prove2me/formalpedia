-- Prove2me | Theorems.hex_35.hex_cf.Thm_PositivityTheory_Xgn_AdaptedEigenbasis_exists_dual
-- name    : PositivityTheory.Xgn.AdaptedEigenbasis.exists_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:43.39343+00:00
-- url     : https://prove2.me/theorems/35cfe2e1-7f59-539a-bdc1-09eee586487b
-- title:
--   Adapted Eigenbasis: exists dual
-- statement:
--   The Adapted Eigenbasis construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AdaptedEigenbasisExists.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AdaptedEigenbasisExists.lean#L9-L16

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_8a.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AdaptedEigenbasisExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AdaptedEigenbasis
variable {E : Type} [Field E] [NumberField E] {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem PositivityTheory.Xgn.AdaptedEigenbasis.exists_dual {q : ℕ} {w : Fin q → W} (hw : LinearIndependent K w) :
    ∃ f : Fin q → Module.Dual K W, ∀ j j', f j (w j') = if j = j' then 1 else 0 := by sorry
