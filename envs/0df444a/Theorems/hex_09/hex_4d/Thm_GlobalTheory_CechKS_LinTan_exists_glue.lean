-- Prove2me | Theorems.hex_09.hex_4d.Thm_GlobalTheory_CechKS_LinTan_exists_glue
-- name    : GlobalTheory.CechKS.LinTan.exists_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:53.391891+00:00
-- url     : https://prove2.me/theorems/094d435d-8a98-58ce-b2a2-ec6ab40fa793
-- title:
--   Lin Tan: exists glue
-- statement:
--   The Lin Tan construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCombinationTangentVectorsAffineOpen.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearCombinationTangentVectorsAffineOpen.lean#L52-L63

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartPtChartPt
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCombinationTangentVectorsAffineOpen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory.CechKS
set_option autoImplicit false
open GlobalTheory GlobalTheory.CechKS GlobalTheory.CechKS.LinTan
open GlobalTheory.FlagMod

theorem GlobalTheory.CechKS.LinTan.exists_glue {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (e : A →+* B) (d : Fin n → (A →+* DualNumber B))
    (hd : ∀ a f, (d a f).fst = e f) : ∃ q : A →+* TrivSqZeroExt B (Fin n → B),
      ∀ f, (q f).fst = e f ∧ ∀ a, (q f).snd a = (d a f).snd := by sorry
