-- Prove2me | Theorems.hex_16.hex_70.Thm_Formalism_IndefR_Seed_FrmC_stdLat_std
-- name    : Formalism.IndefR.Seed.FrmC.stdLat_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:25:32.258817+00:00
-- url     : https://prove2.me/theorems/1670f217-2842-561b-b9ff-4df757540b3d
-- title:
--   Frm C: std Lat std
-- statement:
--   The Frm C construction uses the std Lat std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L326-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L326-L348

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Seed.FrmC.stdLat_std {E : Type} [Field E] [NumberField E] [StarRing E] (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x))
    (N : ℕ) (neg : Fin N → Bool) (p q : ℕ) (x : Fin N → E) :
    (∑ i, x i • (Examples₂.stdSpace hstar N neg p q).frame i ∈ (Examples₂.stdSpace hstar N neg p q).L0) ↔ ∀ i, IsIntegral ℤ (x i) := by sorry
