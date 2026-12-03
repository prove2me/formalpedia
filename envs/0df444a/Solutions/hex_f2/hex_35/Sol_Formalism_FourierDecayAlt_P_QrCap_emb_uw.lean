-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.emb_uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:07.00763+00:00
-- url     : https://prove2.me/submissions/4c4e5c30-7fd8-4a17-a9aa-fef8d0a81509

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_88.hex_e2.Thm_Formalism_FourierDecayAlt_P_QrCap_blockW_uh
import Theorems.hex_49.hex_0f.Thm_Formalism_FourierDecayAlt_P_QrCap_blockW_fix
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r} (hgU : g ∈ UH (Hpk k r))
    (hgfix : ∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a))
    (s : ℂ) (hgz : g *ᵥ (s • bvec (wI k r (Fin.last k))) = z) {h : Matrix (Fin k) (Fin k) ℂ} (hh : hᴴ * h = 1) :
    g * PI.UpqRep.blockW k r h * g⁻¹ ∈ UWset k r z := by
  have hgg : ∀ x, g⁻¹ *ᵥ (g *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, Qx8.inv_mul_uh hgU, Matrix.one_mulVec]
  have hfix : ∀ x l, ¬ PI.HwUniqW.InB k r l → g *ᵥ bvec l = x → (g * PI.UpqRep.blockW k r h * g⁻¹) *ᵥ x = x := by
    intro x l hl hx
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hx, hgg, blockW_fix h hl]
  refine ⟨WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul hgU (blockW_uh hh)) (WeylGroupFacts.uh_inv hgU), fun a => ⟨?_, ?_⟩, ?_⟩
  · refine hfix _ (eI k r a) ?_ (hgfix a).1
    unfold PI.HwUniqW.InB; simp only [eI]; omega
  · refine hfix _ (esI k r a) ?_ (hgfix a).2
    have := a.isLt
    unfold PI.HwUniqW.InB; simp only [esI]; omega
  · rw [← hgz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgg, Matrix.mulVec_smul, blockW_fix h (by unfold PI.HwUniqW.InB; simp only [wI, Fin.val_last]; omega)]
end Formalism.FourierDecayAlt.P.QrCap
