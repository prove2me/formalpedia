-- Prove2me | solution 1 for GlobalTheory.AdmBK.admBK_loc_of_blochKato_tateDuality_euler
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:45:07.987877+00:00
-- url     : https://prove2.me/submissions/57494d4c-158d-42a2-86b0-60d498a70a1a

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllPrimesOfBlochKato
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_c3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionFormulaConcretePeriodRings
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_04.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalConditionAllLocalizations
import Theorems.hex_21.hex_d1.Thm_Formalism_MainNotions_N_bloch_kato_annihilators_of
import Theorems.hex_33.hex_2b.Thm_GlobalTheory_AdmBK_blochKato_dimFormula_all_finiteExt_coeffField
import Theorems.hex_c0.hex_8f.Thm_GlobalTheory_AdmBK_litGoodO_all
import Theorems.hex_c2.hex_e1.Thm_GlobalTheory_BlochKatoLocalOfHyp_blochKatoLocal_allPrimes_of_blochKato
import Theorems.hex_42.hex_09.Thm_GlobalTheory_TateTop_tateH2_of_duality_loc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.AdmBK
theorem solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.admBK i := by
  intro hBK hTD hEC D i
  exact bloch_kato_annihilators_of D i (GlobalTheory.BlochKatoLocalOfHyp.blochKatoLocal_allPrimes_of_blochKato hBK hTD hEC D)
    (fun l _ K => GlobalTheory.TateTop.tateH2_of_duality_loc hTD l (D.loc l) K) (blochKato_dimFormula_all_finiteExt_coeffField D) litGoodO_all
