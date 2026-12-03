-- Prove2me | Theorems.hex_39.hex_a8.Thm_GlobalTheory_MemLoc_XiHaus_xi_coeff_zero_ne
-- name    : GlobalTheory.MemLoc.XiHaus.xi_coeff_zero_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:07.514954+00:00
-- url     : https://prove2.me/theorems/39a8243e-50d9-5f34-af7c-10d93f85b5c5
-- title:
--   Xi Haus: xi coeff zero ne
-- statement:
--   The Xi Haus construction uses the xi coeff zero ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfForallXiPowDvd.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfForallXiPowDvd.lean#L29-L33

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.XiHaus
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.XiHaus.xi_coeff_zero_ne {e : Per.Fl l} (he : IsEps e) : (xi e).coeff 0 ≠ 0 := by sorry
