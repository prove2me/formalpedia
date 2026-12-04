-- Prove2me | Theorems.hex_12.hex_d0.Thm_GlobalTheory_Proof_latticeJetsIntegral_iff_integralFrames_jetsInt_frames
-- name    : GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetsInt_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:57:17.102167+00:00
-- url     : https://prove2.me/theorems/12d0159f-9a44-53d9-b6b8-cc587e8b248f
-- title:
--   lattice Jets Integral iff integral Frames: jets Int frames
-- statement:
--   The lattice Jets Integral iff integral Frames construction uses the jets Int frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L34-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L34-L62

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_dd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames
open MvPowerSeries GlobalTheory.Proof.DirectionalDerivative

theorem GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetsInt_frames : ∀ (D : D7) (N N' : ℕ) (p : ℕ) [Fact p.Prime] (lm : TaylorLogMetric.Qbar →+* ℂ_[p]), ∀ (Yl : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)) (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]), (JetsInt D lm Yl F ↔ ∀ (n : ℕ) (y : Fin n → Matrix (Fin N') (Fin N) D.host.E), (∀ j, y j ∈ Yl) → JetsIntegral (atLin (fun k j => tauEmb D lm k.1 (y j k.2.1 k.2.2)) (fun j => MvPowerSeries.X j) F)) ∧ (JetsInt D lm Yl F → ∀ (ν : Type) [Fintype ν] (M : D.what₂.Tau × Fin N' × Fin N → ν → ℂ_[p]), (∀ x, ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (y : Fin n → Matrix (Fin N') (Fin N) D.host.E), (∀ j, ‖r j‖ ≤ 1) ∧ (∀ j, y j ∈ Yl) ∧ ∀ k, M k x = ∑ j, r j * tauEmb D lm k.1 (y j k.2.1 k.2.2)) → JetsIntegral (atLin M (fun j => MvPowerSeries.X j) F)) := by sorry
