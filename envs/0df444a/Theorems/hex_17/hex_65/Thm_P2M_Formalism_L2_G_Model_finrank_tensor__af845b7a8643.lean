-- Prove2me | Theorems.hex_17.hex_65.Thm_P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643
-- name    : P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:40.105794+00:00
-- url     : https://prove2.me/theorems/176573a2-5f3d-54d0-8927-81e031509b34
-- title:
--   P2 M Formalism L2 G Model finrank tensor  af845b7a8643: P2 M Formalism L2 G Model finrank tensor  af845b7a8643
-- statement:
--   The P2 M Formalism L2 G Model finrank tensor  af845b7a8643 construction uses the P2 M Formalism L2 G Model finrank tensor  af845b7a8643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L318-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L318-L328

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643 (Kf : Type) [Field Kf] (S : Type) [Fintype S] [DecidableEq S] (k n : ℕ)
    (ν : S → Fin n → ℕ) :
    Module.finrank Kf (tensorLat Kf Kf fun s => dualWeyl Kf k n (ν s)) =
      ∏ s, Module.finrank Kf (dualWeyl Kf k n (ν s)) := by sorry

alias «Formalism».«L2».«G».«Model».«finrank_tensor'» := P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643
