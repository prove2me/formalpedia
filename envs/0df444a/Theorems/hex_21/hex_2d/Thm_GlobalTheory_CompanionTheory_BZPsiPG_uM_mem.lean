-- Prove2me | Theorems.hex_21.hex_2d.Thm_GlobalTheory_CompanionTheory_BZPsiPG_uM_mem
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.uM_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:19:00.227564+00:00
-- url     : https://prove2.me/theorems/212da671-5acb-57b0-aa42-7b1691b0fa43
-- title:
--   BZPsi PG: u M mem
-- statement:
--   The BZPsi PG construction uses the u M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUMOfMem.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUMOfMem.lean#L41-L41

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_6f.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinear
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.BZPsiPG.uM_mem (n : ℕ) (y : Fin n → k) : uM k n y ∈ MirUin k n := by sorry
