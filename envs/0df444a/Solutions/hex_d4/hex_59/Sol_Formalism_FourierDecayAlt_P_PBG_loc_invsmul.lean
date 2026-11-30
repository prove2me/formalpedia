-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.loc_invsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:22:17.67396+00:00
-- url     : https://prove2.me/submissions/69750cb0-3c22-4fa4-8138-48dde2590317

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Definitions.hex_83.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermIdentity
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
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
theorem _root_.solution {f : Mat k r → E} {g : Mat k r} (φ : Mat k r → ℂ) (hφ : ContDiff ℝ ⊤ φ) (hg : φ g ≠ 0)
    (h : Loc (⊤ : ℕ∞) f g) : Loc (⊤ : ℕ∞) (fun x => (φ x)⁻¹ • f x) g := by
  obtain ⟨U, f', hU, hgU, hf', he⟩ := h
  refine ⟨U ∩ {x | φ x ≠ 0}, fun x => (φ x)⁻¹ • f' x,
    hU.inter (isOpen_ne_fun hφ.continuous continuous_const), ⟨hgU, hg⟩, ?_,
    fun x hx hxG => by simp only [he x hx.1 hxG]⟩
  exact (((hφ.of_le le_top).contDiffOn).inv (fun x (hx : x ∈ U ∩ {x | φ x ≠ 0}) => hx.2)).smul
    (hf'.mono Set.inter_subset_left)
end Formalism.FourierDecayAlt.P.PBG
