-- Prove2me | Theorems.hex_3c.hex_52.Thm_GlobalTheory_PetDef_nrm_eq_zero
-- name    : GlobalTheory.PetDef.nrm_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:46:15.850912+00:00
-- url     : https://prove2.me/theorems/3c528ed2-1089-50cd-8583-ffbde7bb3a58
-- title:
--   Pet Def: nrm eq zero
-- statement:
--   The Pet Def construction uses the nrm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RdZeroOfPetAt.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RdZeroOfPetAt.lean#L130-L135

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_7b.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadLeaves
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_LocClauseOfUnifPlaces
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelMulArchimedeanMemNhdsStatement
import Definitions.hex_7f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfRestrictionsVanishStatement
import Definitions.hex_5d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdZeroOfPetAt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.PetDef
open MeasureTheory Formalism.L2.Theta Formalism.BasicNotions.TH ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Topology TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.PetDef.nrm_eq_zero : ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o →
    2 < Module.finrank ℚ D.host.E / 2 → ∀ (G : WTZ D.host.E) (v : InfinitePlace Y.d.c₂.F) (x : Y.V G),
    Y.nrm G v.embedding x = 0 → x = 0 := by sorry
