-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.loc_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:25:40.010078+00:00
-- url     : https://prove2.me/submissions/4302df7c-15ae-419b-b230-bab4f4af4ddf

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Definitions.hex_83.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermIdentity
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_cf.hex_b4.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_loc_add
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_27.hex_25.Thm_Formalism_FourierDecayAlt_Q_EabGlW_loc_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val


attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC

set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {ι : Type*} (s : Finset ι) (F : ι → Mat k r → E) {g : Mat k r}
    (h : ∀ i ∈ s, Loc (⊤ : ℕ∞) (F i) g) : Loc (⊤ : ℕ∞) (fun x => ∑ i ∈ s, F i x) g := by
  induction s using Finset.induction_on with
  | empty => simpa using loc_zero' (E := E) g
  | insert a s ha ih =>
    have := loc_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi]))) 1
    convert this using 1
    funext x
    rw [Finset.sum_insert ha, one_smul]
end Formalism.FourierDecayAlt.P.PBG
