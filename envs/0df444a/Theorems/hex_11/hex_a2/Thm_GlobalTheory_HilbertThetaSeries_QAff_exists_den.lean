-- Prove2me | Theorems.hex_11.hex_a2.Thm_GlobalTheory_HilbertThetaSeries_QAff_exists_den
-- name    : GlobalTheory.HilbertThetaSeries.QAff.exists_den
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:01:54.307766+00:00
-- url     : https://prove2.me/theorems/11a240c9-f579-535e-9563-20308776779d
-- title:
--   QAff: exists den
-- statement:
--   The QAff construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HasQExpansionAffineTranslateCoeff.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HasQExpansionAffineTranslateCoeff.lean#L79-L93

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_ad.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HasQExpansionAffineTranslateCoeff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a2.hex_79.Thm_Formalism_L2_G_Triv_exists_den
import Theorems.hex_84.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_den
import Theorems.hex_6b.hex_25.Thm_Formalism_L2_LamCM_A2_exists_den
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_8f.hex_46.Thm_Formalism_L2_SG_Pf_UnipB_exists_den
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_2f.hex_dc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_den
import Theorems.hex_5a.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_exists_den
import Theorems.hex_67.hex_b2.Thm_GlobalTheory_DualLat_exists_den
import Theorems.hex_90.hex_ee.Thm_GlobalTheory_GridWeil_exists_den
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_a8.hex_19.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_den_6be64aadeaa6
import Theorems.hex_2c.hex_08.Thm_PI_SelfDualLoc_W_ND_exists_den
import Theorems.hex_55.hex_b4.Thm_PI_TermsAtPtFiniteW_CellW_exists_den
import Theorems.hex_d8.hex_65.Thm_PI_WAU_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.QAff
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
omit [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.QAff.exists_den (x : F) : ∃ E : ℕ, 0 < E ∧ IsIntegral ℤ ((E : F) * x) := by sorry
