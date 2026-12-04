-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.ms_psiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:31.048853+00:00
-- url     : https://prove2.me/submissions/bed45879-f4ae-4752-8240-d8f8b3f1fc6c

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Theorems.hex_a4.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_ofC
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rnC
import Theorems.hex_ee.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rnC_inv
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_09.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_inv
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_f5.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_measurable_block_three
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
variable {k j ρ : ℕ}
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (q₀ : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ)) (h₀ : (Matrix.of q₀.2.1).det ≠ 0) :
    MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => psiC q) q₀ := by
  have hZ : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => Matrix.of q.2.1) q₀ := ms_ofC (contDiffAt_fst.comp q₀ contDiffAt_snd)
  have hγ : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => Matrix.of q.2.2) q₀ := ms_ofC (contDiffAt_snd.comp q₀ contDiffAt_snd)
  have hR1 : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => (Rn k j ρ q.1.1)⁻¹) q₀ := ms_rnC_inv (contDiffAt_fst.comp q₀ contDiffAt_fst)
  have hR2 : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => Rn k j ρ q.1.2) q₀ := ms_rnC (contDiffAt_snd.comp q₀ contDiffAt_fst)
  have hZi : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => (Matrix.of q.2.1)ᴴ⁻¹) q₀ :=
    ms_inv (ms_conjT hZ) (by rw [Matrix.det_conjTranspose]; exact (star_ne_zero).2 h₀)
  have hM : MS (fun q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) => mMap k j ρ (Matrix.of q.2.1) (Matrix.of q.2.2)) q₀ := by
    unfold mMap
    exact measurable_block_three (ms_const _) (ms_const _) (ms_mul hZi (ms_const _)) (ms_const _) hγ (ms_const _)
      (ms_mul (ms_const _) hZ) (ms_const _) (ms_const _)
  unfold psiC
  exact ms_mul (ms_mul hR1 hM) hR2
end Formalism.FourierDecayAlt.P.PBI
