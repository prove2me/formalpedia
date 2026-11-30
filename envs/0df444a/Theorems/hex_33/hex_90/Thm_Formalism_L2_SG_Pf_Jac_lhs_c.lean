-- Prove2me | Theorems.hex_33.hex_90.Thm_Formalism_L2_SG_Pf_Jac_lhs_c
-- name    : Formalism.L2.SG.Pf.Jac.lhs_c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:18:53.95714+00:00
-- url     : https://prove2.me/theorems/33901f3c-cab3-5684-81e8-bf00754de4e1
-- title:
--   Jac: lhs c
-- statement:
--   The Jac construction uses the lhs c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L326-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L326-L354

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.Jac.lhs_c {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) (hW : WbHaar) {z z' : Fin (2 * r + k + 1) → ℂ} (hk : 1 ≤ k)
    (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {μb μW μW' : Measure (Mt k r)}
    (hμb : IsGaugeOn (Formalism.FourierDecayAlt.B2.UWb k r) μb) (hμW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW)
    (hμW' : Formalism.MainNotions.S.IsHaarOn (UWset k r z') μW') {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hma : μW Set.univ = ENNReal.ofReal a) (hma' : μW' Set.univ = ENNReal.ofReal a')
    {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hsec : IsSection k r z z' μsec) (c : Fin r → ℂ) :
    ∫⁻ n, ∫⁻ m, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 * Matrix.of m * (Matrix.of n')⁻¹) i j)
      ∂(N1 k r) ∂μb ∂(N1 k r) =
    ENNReal.ofReal (wbConst k (Tz k r z) (Tz k r z') a a') *
      ∫⁻ ζ : ℂ, ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k (Tz k r z) (Tz k r z') ζ) *
        Jint φ μW μW' (bigCell k r c (μsec ζ)) := by sorry
