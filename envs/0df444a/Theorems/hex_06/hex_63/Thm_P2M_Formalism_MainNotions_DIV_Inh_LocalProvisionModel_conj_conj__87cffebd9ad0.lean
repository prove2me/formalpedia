-- Prove2me | Theorems.hex_06.hex_63.Thm_P2M_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_conj_conj__87cffebd9ad0
-- name    : P2M_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_conj_conj__87cffebd9ad0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:44:47.154223+00:00
-- url     : https://prove2.me/theorems/0663b2ef-b98e-5b63-ab09-236224513927
-- title:
--   P2 M Formalism Main Notions DIV Inh Local Provision Model conj conj  87cffebd9ad0: P2 M Formalism Main Notions DIV Inh Local Provision Model conj conj  87cffebd9ad0
-- statement:
--   The P2 M Formalism Main Notions DIV Inh Local Provision Model conj conj  87cffebd9ad0 construction uses the P2 M Formalism Main Notions DIV Inh Local Provision Model conj conj  87cffebd9ad0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L50-L54

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)

theorem P2M_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_conj_conj__87cffebd9ad0 (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry

alias «Formalism».«MainNotions».«DIV».«Inh».«LocalProvisionModel».«conj_conj'» := P2M_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_conj_conj__87cffebd9ad0
