-- Prove2me | solution 1 for GlobalTheory.LevNorm.conj_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:37.203555+00:00
-- url     : https://prove2.me/submissions/b0b638bf-f45f-4739-8421-6423e27b85b2

import Mathlib
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupConjugateTransposeMatrixStatement
import Definitions.hex_af.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComplementFrameDiagModConductorStatement
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerSubConjNotMemSelfConjugatePlaceStatement
import Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugateStatement
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SettingNormaliser
import Theorems.hex_f1.hex_46.Thm_GlobalTheory_LevNorm_sigInt_oToS
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA
import Theorems.hex_fd.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_star_intOE
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_65.hex_97.Thm_GlobalTheory_ConjResidueSurj_sigInt_oToS
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_11.hex_e8.Thm_GlobalTheory_LevNorm_PlaceSys_r_conj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis Formalism.UG
open Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar kField
namespace GlobalTheory.LevNorm
theorem _root_.solution (I : AutInst)
    (Z : PlaceSys (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (Formalism.L2.Herm.intAf I.F I.E) (Pl I.E) (fun Q => kP Q) (fun Q => resS I.F Q))
    {Q Q' : Pl I.E} (h : sigA I (Z.e Q) = Z.e Q') : ∀ c ∈ Q.asIdeal, ∃ c' ∈ Q'.asIdeal, (c' : I.E) = star (c : I.E) := by
  intro c hc
  obtain ⟨c', hc'⟩ := star_intOE I (a := (c : I.E)) ⟨c, rfl⟩
  refine ⟨c', ?_, hc'⟩
  have h1 : resS I.F Q' (sigInt I (oToS I.F I.E c)) = 0 :=
    Z.r_conj (σ := sigA I) (sigA_sigA I) (fun s hs => sigA_mem I hs) h (oToS I.F I.E c)
      ((resS_oToS Q c).trans (Ideal.Quotient.eq_zero_iff_mem.2 hc))
  rw [sigInt_oToS I hc', resS_oToS] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1
end GlobalTheory.LevNorm
