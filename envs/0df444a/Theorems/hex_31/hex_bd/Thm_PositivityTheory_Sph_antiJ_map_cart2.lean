-- Prove2me | Theorems.hex_31.hex_bd.Thm_PositivityTheory_Sph_antiJ_map_cart2
-- name    : PositivityTheory.Sph.antiJ_map_cart2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:00:48.388163+00:00
-- url     : https://prove2.me/theorems/31bd76ae-5253-57c0-9914-fcf5a32aef63
-- title:
--   Sph: anti J map cart2
-- statement:
--   The Sph construction uses the anti J map cart2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/InvMemKgKCart2.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/InvMemKgKCart2.lean#L18-L21

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_a4.hex_c4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_InvMemKgKCart2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L}
omit [Valued L (WithZero (Multiplicative ℤ))]

theorem PositivityTheory.Sph.antiJ_map_cart2 (n : ℕ) : (antiJ L n).map c = antiJ L n := by sorry
