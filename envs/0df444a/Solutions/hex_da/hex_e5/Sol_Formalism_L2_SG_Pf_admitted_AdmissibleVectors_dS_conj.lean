-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.AdmissibleVectors.dS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:20.6016+00:00
-- url     : https://prove2.me/submissions/a4729883-b981-4fba-92d6-a485acfd99f4

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
import Theorems.hex_c6.hex_8c.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_hasDerivAt_dS
import Theorems.hex_02.hex_03.Thm_Formalism_MainNotions_BridgeCPX_rep_inv_apply
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_BridgeCPX_rep_mul
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.L2.SG.Pf.admitted.AdmissibleVectors
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.SG.Pf.admitted.AdmissibleVectors
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (w : H) (g : UJ ε) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    {v : H} (hv : v ∈ Vsub ε hσ w) :
    σ (umat g) (dS σ X v) = dS σ (umat g * X * umat g⁻¹) (σ (umat g) v) := by
  have hd := hasDerivAt_dS hσ w hv hX
  have h2 : HasDerivAt (fun t : ℝ => σ (umat g) (σ (NormedSpace.exp ((t : ℂ) • X)) v)) (σ (umat g) (dS σ X v)) 0 :=
    ((σ (umat g)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • (umat g * X * umat g⁻¹))) (σ (umat g) v)) =
      fun t : ℝ => σ (umat g) (σ (NormedSpace.exp ((t : ℂ) • X)) v) := by
    funext t
    have hinv : umat g⁻¹ = (umat g)⁻¹ := Matrix.coe_units_inv _
    have h1 : NormedSpace.exp ((t : ℂ) • (umat g * X * umat g⁻¹)) = umat (g * expG ε X t * g⁻¹) := by
      rw [show umat (g * expG ε X t * g⁻¹) = umat g * umat (expG ε X t) * umat g⁻¹ from rfl, umat_expG hX, hinv,
        ← Matrix.exp_conj _ _ (Units.isUnit _), Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, rep_mul hσ, rep_inv_apply hσ, rep_mul hσ, umat_expG hX]
  unfold dS
  rw [he]
  exact h2.deriv.symm
end Formalism.L2.SG.Pf.admitted.AdmissibleVectors
