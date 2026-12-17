-- Prove2me | Theorems.hex_12.hex_ec.Thm_GlobalTheory_VarFlag_barComp_iff
-- name    : GlobalTheory.VarFlag.barComp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:05.156495+00:00
-- url     : https://prove2.me/theorems/12ec9443-f941-587f-8128-9260304c4f6e
-- title:
--   Var Flag: bar Comp iff
-- statement:
--   The Var Flag construction uses the bar Comp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpaceComponentSmoothProjectiveConnected.lean#L36-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagSpaceComponentSmoothProjectiveConnected.lean#L36-L69

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfFieldPointRelationProperStatement
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartFramesEigenFramesLocalRingStatement
import Definitions.hex_20.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePointFramesTriangularComponentStatement
import Definitions.hex_1c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundaryStatement
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelPointCarriesUniqueFlagBundlePointStatement
import Definitions.hex_6c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelCarriesSameFlagsFieldExtensionStatement
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelCarriesSameFlagsSpecialiseValuationRingStatement
import Definitions.hex_eb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelToFlagBundleLocallyQuasiFiniteStatement
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoFlagModelFlagBundleOverModuliStatement
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VarFlag
open GlobalTheory.FlagMod (FlagCover FlagModel Frames)
open GlobalTheory.ShFam (EigFrame FlagCpt)
open ReciprocityTheory.AnForm.R.FinalTheorems (Snc)
open GlobalTheory.Toroidal (gen genι genStr genBd genBdIdeal)
open GlobalTheory.CompHS (Y₀ inc₀ str₀ barComp U₀ IsVariety₀ TorFlag dense_U₀ flagStr flagOpen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}

theorem GlobalTheory.VarFlag.barComp_iff (Z : Formalism.L2.Pj.Comp Xo c) (B : Formalism.L2.Pj.Comp Xo c → GlobalTheory.ProjVar.Var c.F) (j : ∀ i, (B i).X ⟶ gen Y)
    (h1 : ∀ i, IsOpenImmersion (j i)) (h2 : ∀ i, ∀ p ∈ i.1, Y.jQ p ∈ Set.range (j i))
    (h3 : ∀ z : gen Y, ∃! i, z ∈ Set.range (j i)) (w : gen Y) :
    genι Y w ∈ barComp Y Z ↔ w ∈ Set.range (j Z) := by sorry
