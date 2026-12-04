-- Prove2me | Theorems.hex_03.hex_07.Thm_GlobalTheory_CptBesselPairing_integrable_zeta_of_integrable
-- name    : GlobalTheory.CptBesselPairing.integrable_zeta_of_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:31.197565+00:00
-- url     : https://prove2.me/theorems/0307ce59-7c20-58f5-9d21-87ad299e1418
-- title:
--   Cpt Bessel Pairing: integrable zeta of integrable
-- statement:
--   The Cpt Bessel Pairing construction uses the integrable zeta of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L19-L61

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_17.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeff
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CptBesselPairing
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CptBesselPairing.integrable_zeta_of_integrable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
    {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    {μb μW μW' : Measure (Mt k r)} {C : ℝ≥0} (hC : 0 < C) (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    (hsec : IsSection k r z z' μsec) (hW : B.IsHaarOn (UWset k r z) μW) (hW' : B.IsHaarOn (UWset k r z') μW')
    (hmap : μb = (C : ℝ≥0∞) • (rbP k r (Tz k r z) (Tz k r z') μW μW').map (rbPsi k r (Tz k r z) (Tz k r z') μsec))
    (φ : Mt k r → ℂ) (hφ : Integrable φ μb) (ψ : ℂ → ℂ)
    (hψ : ∀ ζ ∈ rbO (Tz k r z) (Tz k r z'), ∀ x y : Mt k r, Matrix.of x ∈ UWset k r z → Matrix.of y ∈ UWset k r z' →
      φ (rbPsi k r (Tz k r z) (Tz k r z') μsec (ζ, (x, y))) = ψ ζ) :
    Integrable fun ζ => (B2.zWeight k (Tz k r z) (Tz k r z') ζ : ℂ) * ψ ζ := by sorry
