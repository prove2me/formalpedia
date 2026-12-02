-- Prove2me | Theorems.hex_07.hex_44.Thm_Formalism_L2_prMt_joint_injective
-- name    : Formalism.L2.prMt_joint_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:31:08.964109+00:00
-- url     : https://prove2.me/theorems/074477b2-7723-4a51-8cb5-82c23070dfaf
-- title:
--   L2: pr Mt joint injective
-- statement:
--   The L2 construction uses the pr Mt joint injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L124-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L124-L142

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.prMt_joint_injective (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) {j : ℕ} {w : D.what₂.places.Pl}
    (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) (y : D.what₂.MtL (D.what₂.muTw w) j)
    (hy : ∀ i (h : i ∈ D.nd.locs j w), D.nd.prMt i (castMtInv D h y) = 0) : y = 0 := by sorry
