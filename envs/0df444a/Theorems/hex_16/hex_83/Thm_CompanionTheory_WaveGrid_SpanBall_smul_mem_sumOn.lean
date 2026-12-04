-- Prove2me | Theorems.hex_16.hex_83.Thm_CompanionTheory_WaveGrid_SpanBall_smul_mem_sumOn
-- name    : CompanionTheory.WaveGrid.SpanBall.smul_mem_sumOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:08.599488+00:00
-- url     : https://prove2.me/theorems/1683fb3e-1ca7-5c66-a7ee-add4766c08e4
-- title:
--   Span Ball: smul mem sum On
-- statement:
--   The Span Ball construction uses the smul mem sum On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L174-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L174-L194

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P PI.UpqRep Matrix CompanionTheory.LimBd.Main CompanionTheory.LimBd.SchurHpk
open scoped InnerProductSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem CompanionTheory.WaveGrid.SpanBall.smul_mem_sumOn {lam : Fin (2 * r + k + 1) → ℝ} {S : Finset (Fin (2 * r + k + 1) → ℤ)} {φ : B.Mat k r → ℂ}
    (hφ : φ ∈ spanOn k r ε lam S) (T : Wq →L[ℂ] Wp) : (fun g => φ g • T) ∈ sumOn k r Wp Wq ε lam S := by sorry
