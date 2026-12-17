-- Prove2me | Theorems.hex_01.hex_31.Thm_P2M_GlobalTheory_CdvrLiftCp_norm_p_lt_one__2581700e7a10
-- name    : P2M_GlobalTheory_CdvrLiftCp_norm_p_lt_one__2581700e7a10
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:07.995618+00:00
-- url     : https://prove2.me/theorems/0131c835-2a82-526e-a764-0f5d68504f10
-- title:
--   P2 M Global Theory Cdvr Lift Cp norm p lt one  2581700e7a10: P2 M Global Theory Cdvr Lift Cp norm p lt one  2581700e7a10
-- statement:
--   The P2 M Global Theory Cdvr Lift Cp norm p lt one  2581700e7a10 construction uses the P2 M Global Theory Cdvr Lift Cp norm p lt one  2581700e7a10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDvrExtension.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDvrExtension.lean#L15-L19

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
noncomputable section
open GlobalTheory GlobalTheory.CdvrLiftCp

theorem P2M_GlobalTheory_CdvrLiftCp_norm_p_lt_one__2581700e7a10 {p : ℕ} [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by sorry

alias «GlobalTheory».«CdvrLiftCp».«norm_p_lt_one'» := P2M_GlobalTheory_CdvrLiftCp_norm_p_lt_one__2581700e7a10
