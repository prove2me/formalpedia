-- Prove2me | Theorems.hex_35.hex_fd.Thm_Formalism_L2_SG_Pf_LocF_exists_const_l2SG_transport_eq_mul_lintegral
-- name    : Formalism.L2.SG.Pf.LocF.exists_const_l2SG_transport_eq_mul_lintegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:01.638667+00:00
-- url     : https://prove2.me/theorems/35fdc871-9246-5ba4-b0c4-918a92e18197
-- title:
--   Loc F: exists const l2 SG transport eq mul lintegral
-- statement:
--   The Loc F construction uses the exists const l2 SG transport eq mul lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L40-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L40-L227

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
open Classical Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.LocF.exists_const_l2SG_transport_eq_mul_lintegral {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) {Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ}
    {Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.QuantumDeterminants.Hpk k r) {z : Fin (2 * r + k + 1) → ℂ}
    (K : Set (Formalism.REAL.UJ ε)) (hKc : IsClosed K) (hKg : QPK.IsGrp K)
    (hd : ∀ γ : Formalism.REAL.UJ ε, Formalism.L2.SG.RealObj.trG Q Qi γ ∈ Formalism.QuantumDeterminants.Sset k r z ↔ γ ∈ K)
    (hSsub : Formalism.QuantumDeterminants.Sset k r z ⊆ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    {μSB νB : Measure (Formalism.QuantumDeterminants.Mt k r)} (hSB : IsHaarOn (Formalism.QuantumDeterminants.Sset k r z) μSB)
    (hQB : IsQuotMeas ((Formalism.REAL.muG ε).map (fun γ => Matrix.of.symm (Formalism.L2.SG.RealObj.trG Q Qi γ))) μSB νB)
    {μS νl : Measure (Formalism.REAL.UJ ε)} (hS : QPK.InvOn μS K)
    (hWl : ∀ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(Formalism.REAL.muG ε) = ∫⁻ x, ∫⁻ s, F (s * x) ∂μS ∂νl)
    {β : Formalism.REAL.UJ ε → ℝ≥0∞} (hβm : Measurable β) (hβ1 : ∀ x, ∫⁻ s, β (s * x) ∂μS = 1)
    {V : Type} [NormedAddCommGroup V] (f : Formalism.REAL.UJ ε → V) (hf : Continuous f)
    (hfK : ∀ s ∈ K, ∀ x, ‖f (s * x)‖ = ‖f x‖) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ l2SG νB (wTg Q Qi f) = c * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂νl := by sorry
