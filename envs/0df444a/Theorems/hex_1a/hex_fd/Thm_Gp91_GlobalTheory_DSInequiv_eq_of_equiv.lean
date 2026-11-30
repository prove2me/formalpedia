-- Prove2me | Theorems.hex_1a.hex_fd.Thm_Gp91_GlobalTheory_DSInequiv_eq_of_equiv
-- name    : Gp91.GlobalTheory.DSInequiv.eq_of_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:13.930134+00:00
-- url     : https://prove2.me/theorems/1afd39c8-5950-5ee8-aa11-d8bef3b584ac
-- title:
--   DSInequiv: eq of equiv
-- statement:
--   The DSInequiv construction uses the eq of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DiscreteSeriesParameterUnique.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DiscreteSeriesParameterUnique.lean#L142-L153

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f2.hex_b0.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Gp91.GlobalTheory
open Gp91.GlobalTheory.DSInequiv
open PI.DSInfCharCap
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Gp91.GlobalTheory.DSInequiv.eq_of_equiv {mu mu' : Fin n → ℝ} (hm : Formalism.QuantumDeterminants.IsHCParam mu) (hm' : Formalism.QuantumDeterminants.IsHCParam mu')
    (h : ∀ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) τ, ∀ Y : ℂ,
      actU ε τ (Formalism.REAL.qdet (Egl n) (Y + ((n : ℂ) - 1) / 2)) v = Formalism.QuantumDeterminants.capP (fun s => (mu s : ℂ)) Y • v)
    (h' : ∀ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) τ', ∀ Y : ℂ,
      actU ε τ' (Formalism.REAL.qdet (Egl n) (Y + ((n : ℂ) - 1) / 2)) v = Formalism.QuantumDeterminants.capP (fun s => (mu' s : ℂ)) Y • v)
    (V : H ≃L[ℂ] H') (hV : ∀ g, Formalism.REAL.inUJ ε g → ∀ x, V (τ g x) = τ' g (V x))
    {v : H} (hv : v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) τ) (h0 : v ≠ 0) : mu = mu' := by sorry
