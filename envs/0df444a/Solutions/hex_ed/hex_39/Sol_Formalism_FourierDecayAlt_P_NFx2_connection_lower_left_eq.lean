-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx2.connection_lower_left_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:11:10.881084+00:00
-- url     : https://prove2.me/submissions/9f43da9c-736c-4cb1-9801-c6b2fca077a9

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_65.hex_04.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_const
import Theorems.hex_da.hex_88.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_add
import Theorems.hex_da.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_sub
import Theorems.hex_a9.hex_80.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_mul
import Theorems.hex_59.hex_5d.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_sum
import Theorems.hex_d0.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_id_smul
import Theorems.hex_c9.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_eq
import Theorems.hex_5f.hex_25.Thm_Formalism_FourierDecayAlt_P_NFx2_H_poly
import Theorems.hex_50.hex_97.Thm_Formalism_FourierDecayAlt_P_NFx2_sc_isPF_xA
import Theorems.hex_d7.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_sc_isPF_xEx
import Theorems.hex_24.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx2_connection_lowering_eq
import Theorems.hex_04.hex_af.Thm_Formalism_FourierDecayAlt_P_NFx2_connection_lower_left_entry
import Theorems.hex_6b.hex_43.Thm_Formalism_FourierDecayAlt_P_NFx2_connection_lower_left_regular
import Theorems.hex_37.hex_23.Thm_UpperTheory_Reformulated_B_IsPFSum_isPF_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {L0 : PreLevel A P.r} {QQ : ℂ → Matrix (Fin 2) (Fin 2) A} {κ : (M.Ty P → ℂ) →ₐ[ℂ] A}
  {b : M.Ty P → A} {SS : ℕ → A}
namespace Formalism.FourierDecayAlt.P.NFx2
theorem _root_.solution (h : SHyp P L0 QQ κ) (hF : SForm P L0 QQ κ b SS) (hR : Raises κ SS) (Y : ℂ) :
    QQ Y 1 0 = (Q.NFData.QQ (⟨sc_LL h hF, κ, SS⟩ : Q.NFData P A) Y) 1 0 := by
  have hpf : IsPF fun Y => (Q.NFData.QQ (⟨sc_LL h hF, κ, SS⟩ : Q.NFData P A) Y) 1 0 := by
    simp_rw [connection_lower_left_entry, connection_lowering_eq]
    refine isPF_add (isPF_mul (isPF_mul (isPF_const _) (sc_isPF_xA κ)) (isPF_sub (isPF_const _) (isPF_id_smul _)))
      (isPF_sum _ fun l _ => isPF_mul (isPF_const _) (sc_isPF_xEx κ {l}))
  exact isPF_eq (H_poly h 1 0) hpf (reg_infinite P) (fun Y hY => connection_lower_left_regular h hF hR hY) Y
end Formalism.FourierDecayAlt.P.NFx2
