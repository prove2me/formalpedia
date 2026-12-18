-- Prove2me | Theorems.hex_2a.hex_ca.Thm_GlobalTheory_TwV_site_law_xiIn
-- name    : GlobalTheory.TwV.site_law_xiIn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:14:40.169839+00:00
-- url     : https://prove2.me/theorems/2aca22c4-d540-550a-b62c-cf1a22a93600
-- title:
--   Tw V: site law xi In
-- statement:
--   The Tw V construction uses the site law xi In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLawAndFixedCoordinateStabiliserLaw.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLawAndFixedCoordinateStabiliserLaw.lean#L20-L48

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PendTThFLtOfKapLawLt
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiExThetaGeneral
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryPeriodNeZeroAndLatticeLaws
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPosBadPrimesNoConjugatePair
import Definitions.hex_9e.hex_c3.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Outright
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLawAndFixedCoordinateStabiliserLaw
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000

theorem GlobalTheory.TwV.site_law_xiIn : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    S.Pair → S.Pos → S.Move → S.Away → S.Law ∧
    Lt.LawInLt (sysS H X std) S.hfin S.E S.hLT (hT.gat_pos u w hg) (J.fd std) t.B t.χ S.lam (GlobalTheory.TwU.ssRec t u μ) (t.rd u μ).lev
      (J.xi0 std S.Xi) S.muT ∧
    AdmLoc.XiIn (sysS H X std) S.E S.hfin S.hst S.hLT (hT.gat_pos u w hg) (J.fd std) t.B t.χ S.lam (GlobalTheory.TwU.ssRec t u μ) (t.rd u μ).lev
      (J.xi0 std S.Xi) S.muT) := by sorry
