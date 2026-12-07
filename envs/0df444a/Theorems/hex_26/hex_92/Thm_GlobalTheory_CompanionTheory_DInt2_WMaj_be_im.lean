-- Prove2me | Theorems.hex_26.hex_92.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_be_im
-- name    : GlobalTheory.CompanionTheory.DInt2.WMaj.be_im
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:20.057172+00:00
-- url     : https://prove2.me/theorems/26922c65-b7ca-54d0-ac34-7f3824506759
-- title:
--   WMaj: be im
-- statement:
--   The WMaj construction uses the be im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L14-L14

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj

theorem GlobalTheory.CompanionTheory.DInt2.WMaj.be_im (h : M22) : (be h).im = h 1 1 := by sorry
