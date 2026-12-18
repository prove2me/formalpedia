-- Prove2me | Theorems.hex_2b.hex_c0.Thm_GlobalTheory_WeilEquivar_prod_zpow_eq
-- name    : GlobalTheory.WeilEquivar.prod_zpow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:33:42.946525+00:00
-- url     : https://prove2.me/theorems/2bc03d43-0b06-5048-80eb-d15e332074aa
-- title:
--   Weil Equivar: prod zpow eq
-- statement:
--   The Weil Equivar construction uses the prod zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalTorusSectionsBasis.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalTorusSectionsBasis.lean#L23-L27

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalTorusSectionsBasis
import Theorems.hex_38.hex_25.Thm_GlobalTheory_EighthPower_prod_zpow_eq
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_SiegelPower_prod_zpow_eq
import Theorems.hex_36.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_T0_prod_zpow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.HalfGeo
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilEquivar

theorem GlobalTheory.WeilEquivar.prod_zpow_eq {U J : Type} [CommGroup U] [Fintype J] (ζ : U) (f : J → ℤ) :
    ∏ i, ζ ^ f i = ζ ^ ∑ i, f i := by sorry
