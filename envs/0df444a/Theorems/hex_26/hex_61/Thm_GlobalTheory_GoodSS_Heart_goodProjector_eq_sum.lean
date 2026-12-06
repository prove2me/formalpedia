-- Prove2me | Theorems.hex_26.hex_61.Thm_GlobalTheory_GoodSS_Heart_goodProjector_eq_sum
-- name    : GlobalTheory.GoodSS.Heart.goodProjector_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:07:53.489342+00:00
-- url     : https://prove2.me/theorems/2661d909-7d2b-545a-a616-de070560613c
-- title:
--   Heart: good Projector eq sum
-- statement:
--   The Heart construction uses the good Projector eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCommutationRealExpansion.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCommutationRealExpansion.lean#L70-L77

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_e7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSetStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOperatorsRationalFormsCommuteStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateFieldStatement
import Definitions.hex_c7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexHeckeConjugatePlacePeterssonAdjointStatement
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReadingStatement
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotentStatement
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKsFormOfAlgebraicFormsIsoStatement
import Definitions.hex_0f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalIntertwine
import Definitions.hex_37.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCommutationRealExpansion
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GoodSS GlobalTheory.GoodSS.Heart
variable {D : D7} (S : RatDat D.ntw)

theorem GlobalTheory.GoodSS.Heart.goodProjector_eq_sum (j : ℕ) (hst : RhoStab S j) (hχ : ChiInLL0 S j) (eC : G0g D.nd → ↥D.LL0)
    (s : Finset (G0g D.nd)) (hs : ∀ g, g ∉ s → eC g = 0) :
    goodProjectorBaseChangeForms S j hst hχ eC = ∑ g ∈ s, (eC g * (chiL S j hχ (S.eG.symm g))⁻¹) •
      LinearMap.baseChange ↥D.LL0 (rhoKG S j hst (S.eG.symm g)) := by sorry
