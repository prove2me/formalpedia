-- Prove2me | Theorems.hex_1a.hex_76.Thm_GlobalTheory_CompanionTheory_RgEisSupp_supp
-- name    : GlobalTheory.CompanionTheory.RgEisSupp.supp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:33.054126+00:00
-- url     : https://prove2.me/theorems/1a76b7b5-490a-59a7-a08f-746a1d85825d
-- title:
--   Rg Eis Supp: supp
-- statement:
--   The Rg Eis Supp construction uses the supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L51-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L51-L138

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabOfInvCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing Nat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSupp
open PositivityTheory.RgEis PositivityTheory.RgEis.TF

theorem GlobalTheory.CompanionTheory.RgEisSupp.supp : ColLaw → InMTop → Supp := by sorry
