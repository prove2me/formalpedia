-- Prove2me | Theorems.hex_2f.hex_c9.Thm_PositivityTheory_Sph_pInvSt
-- name    : PositivityTheory.Sph.pInvSt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:46:32.524546+00:00
-- url     : https://prove2.me/theorems/2fc991e2-22bc-55f6-a975-e728bb1ebb90
-- title:
--   Sph: p Inv St
-- statement:
--   The Sph construction uses the p Inv St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnitLiftSt.lean#L34-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnitLiftSt.lean#L34-L69

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_b4.hex_64.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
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
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas

theorem PositivityTheory.Sph.pInvSt : PInvSt := by sorry
