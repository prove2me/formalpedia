-- Prove2me | Theorems.hex_38.hex_d7.Thm_GlobalTheory_PtExt_spOver_epsHom_ptV
-- name    : GlobalTheory.PtExt.spOver_epsHom_ptV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:11:56.984696+00:00
-- url     : https://prove2.me/theorems/38d7439b-c6e0-5d3f-9d63-d3edde83c4b4
-- title:
--   Pt Ext: sp Over eps Hom pt V
-- statement:
--   The Pt Ext construction uses the sp Over eps Hom pt V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndPullCohomZero.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndPullCohomZero.lean#L25-L32

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseCocycleOnCoverExtendsUpToCoboundaryStatement
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToH1StructureSurjectiveAbelianStatement
import Definitions.hex_6b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleCohomologousOfDeRhamSurjectiveStatement
import Definitions.hex_9a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackPrimitiveCrystallineClassEpsPartIStatement
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PreimageEqTopOfSurjective
import Definitions.hex_22.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndPullCohomZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]

theorem GlobalTheory.PtExt.spOver_epsHom_ptV {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (v : epsR R ⟶ B)
    {D D' : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') (x : Pt A D) :
    spOver (epsHom φ) ≫ ptV v x = ptV v (spOver φ ≫ x) := by sorry
