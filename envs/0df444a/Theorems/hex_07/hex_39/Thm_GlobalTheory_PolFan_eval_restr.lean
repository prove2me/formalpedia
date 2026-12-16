-- Prove2me | Theorems.hex_07.hex_39.Thm_GlobalTheory_PolFan_eval_restr
-- name    : GlobalTheory.PolFan.eval_restr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:39.083463+00:00
-- url     : https://prove2.me/theorems/0739df21-01ab-5198-abba-58b57ae90935
-- title:
--   Pol Fan: eval restr
-- statement:
--   The Pol Fan construction uses the eval restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqAddOfRedVEq.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqAddOfRedVEq.lean#L22-L25

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable (O : Type) [CommRing O] [Module.Finite ℤ O]
variable {O} {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.PolFan.eval_restr [Module.Finite ℤ X] (φ : InvFun ℤ) (B : X → X → ℝ) : (restr O φ).eval X B = φ.eval X B := by sorry
