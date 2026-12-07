-- Prove2me | Theorems.hex_22.hex_dd.Thm_GlobalTheory_AboveL_AbSub_eq_one_of_charpoly
-- name    : GlobalTheory.AboveL.AbSub.eq_one_of_charpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:40.227732+00:00
-- url     : https://prove2.me/theorems/22dde272-dd78-5520-8655-8a0e77dd69a7
-- title:
--   Ab Sub: eq one of charpoly
-- statement:
--   The Ab Sub construction uses the eq one of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOneOfCharpoly.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOneOfCharpoly.lean#L19-L30

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegree
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfCharpoly
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
noncomputable section
open GlobalTheory GlobalTheory.AboveL GlobalTheory.AboveL.AbSub
open Polynomial Module

theorem GlobalTheory.AboveL.AbSub.eq_one_of_charpoly {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hs : f.IsSemisimple) (hc : f.charpoly = (X - 1) ^ finrank ℂ V) : f = 1 := by sorry
