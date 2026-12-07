-- Prove2me | Theorems.hex_0c.hex_af.Thm_GlobalTheory_HeightCounting_TopA_concl_setK
-- name    : GlobalTheory.HeightCounting.TopA.concl_setK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:42.962434+00:00
-- url     : https://prove2.me/theorems/0caf8a38-3c44-54e9-b545-6e438aaa67b9
-- title:
--   Top A: concl set K
-- statement:
--   The Top A construction uses the concl set K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypesTrueOfRayClass.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypesTrueOfRayClass.lean#L44-L54

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_ea.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocalStatement
import Definitions.hex_13.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGeneratorsGreenCuspidalLabellingStatement
import Definitions.hex_1d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfCharOfCharOfHasInfQ
import Definitions.hex_b1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSetAutWdTieLabConj
import Definitions.hex_6e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypes
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyResidueFieldUnitBallEquiv
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtAdicCompletion
import Definitions.hex_f5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWdSide
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesTrueOfRayClass
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.TopA
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.HeightCounting.TopA.concl_setK (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb)
    (rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r) (L : Lay0 D) (hZ : L.ZOk) (hη : L.EtaOk)
    (k1 : L.nd.PlG = D.nd.PlG) (k2 : HEq L.naut.plGw D.naut.plGw) (k3 : HEq L.ntypes.cenAmb D.ntypes.cenAmb)
    (k4 : HEq L.ntypes.cenMt D.ntypes.cenMt) (k5 : L.loc = D.loc) (k6 : HEq (@NData.Om _ _ _ L.nd) (@NData.Om _ _ _ D.nd))
    (k7 : HEq (@NData.instOm _ _ _ L.nd) (@NData.instOm _ _ _ D.nd))
    (k8 : HEq (@NData.algOm _ _ _ L.nd) (@NData.algOm _ _ _ D.nd))
    (k9 : HEq (@NData.plOm _ _ _ L.nd) (@NData.plOm _ _ _ D.nd))
    (h : Concl hL (setK D L hZ hη) (cfK L hZ hη cf) jE rep) : Concl hL D cf jE rep := by sorry
