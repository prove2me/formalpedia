-- Prove2me | Theorems.hex_0d.hex_60.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_gammaPi
-- name    : GroundTheory.PAdicHodge.ExtRobba.gammaPhi_gammaPi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:52.891965+00:00
-- url     : https://prove2.me/theorems/0d60dde9-97f3-4d69-a8d5-5fd8b69d7c98
-- title:
--   Ext Robba: gamma Phi gamma Pi
-- statement:
--   The Ext Robba construction uses the gamma Phi gamma Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L575-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L575-L576

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable (a : ℕ) (σ : normInteger K →+* normInteger K)

theorem GroundTheory.PAdicHodge.ExtRobba.gammaPhi_gammaPi (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (ϖ : normInteger K) : gammaPhi p ι a σ hσ (gammaPi p ι ϖ) = gammaPi p ι (σ ϖ) := by sorry
