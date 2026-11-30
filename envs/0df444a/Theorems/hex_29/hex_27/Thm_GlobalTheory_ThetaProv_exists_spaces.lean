-- Prove2me | Theorems.hex_29.hex_27.Thm_GlobalTheory_ThetaProv_exists_spaces
-- name    : GlobalTheory.ThetaProv.exists_spaces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:59.946235+00:00
-- url     : https://prove2.me/theorems/29270660-b938-5e8a-977f-c180a5f7da95
-- title:
--   Theta Prov: exists spaces
-- statement:
--   The Theta Prov construction uses the exists spaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaXNonemptyProvisional.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaXNonemptyProvisional.lean#L39-L68

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory
open GlobalTheory
open GlobalTheory.ThetaProv
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ThetaProv.exists_spaces (D : D7) (t : ℕ) :
    ∃ (X Y : ℕ → HSp D) (i : ∀ j, (X j).V →ₗ[D.host.E] (Y j).V)
      (i' : (Y D.R.m).V →ₗ[D.host.E] (X D.R.m).V),
      (∀ j, j ≤ D.R.m → (X j).rank = D.R.k + j * (t + 1)) ∧
      (∀ j, j ≤ D.R.m → (X j).SigOK ∧ (X j).IsDefinite) ∧
      (∀ j, j ≤ D.R.m → (Y j).rank = D.R.r + j * t) ∧
      (∀ j, j ≤ D.R.m → (Y j).SigOK) ∧
      (∀ j, j < D.R.m → HSpace.IsIsomEmb (X j) (Y j) (i j)) ∧
      HSpace.IsIsomEmb (Y D.R.m) (X D.R.m) i' ∧
      (t = D.R.t → (∀ j, X j = D.sp.X j) ∧ ∀ j, Y j = D.sp.Y j) := by sorry
