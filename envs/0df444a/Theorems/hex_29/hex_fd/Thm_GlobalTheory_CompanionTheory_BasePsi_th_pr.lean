-- Prove2me | Theorems.hex_29.hex_fd.Thm_GlobalTheory_CompanionTheory_BasePsi_th_pr
-- name    : GlobalTheory.CompanionTheory.BasePsi.th_pr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:48.166029+00:00
-- url     : https://prove2.me/theorems/29fd672d-4795-5dfb-a895-0088d41e5c20
-- title:
--   Base Psi: th pr
-- statement:
--   The Base Psi construction uses the th pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThPr.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThPr.lean#L32-L37

import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ec.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormThetaMul
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.BasePsi.th_pr (f : (AF F)ˣ → ℝ≥0∞) (k : Fˣ) (a : (AF F)ˣ) : th f (pr k * a) = th f a := by sorry
