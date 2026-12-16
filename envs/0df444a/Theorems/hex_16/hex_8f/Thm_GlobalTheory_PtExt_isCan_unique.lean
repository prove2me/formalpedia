-- Prove2me | Theorems.hex_16.hex_8f.Thm_GlobalTheory_PtExt_isCan_unique
-- name    : GlobalTheory.PtExt.isCan_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:14:34.263717+00:00
-- url     : https://prove2.me/theorems/168f2c9a-cd37-5dfe-8eb7-1b20c456da23
-- title:
--   Pt Ext: is Can unique
-- statement:
--   The Pt Ext construction uses the is Can unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionOfDeRhamClassUnique.lean#L36-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionOfDeRhamClassUnique.lean#L36-L111

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleTensorLiftApplyEqTwoPointValueStatement
import Definitions.hex_5d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NaturalPointwiseCochainConstOfGlobalSectionsBaseStatement
import Definitions.hex_ef.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryAStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionOfDeRhamClassUnique
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.isCan_unique (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R)
    (t : G.TorsionTower A) (c : primDR A) (hA : IsAbelianScheme A) (x x' : G.RigExt)
    (hx : IsCan t c x) (hx' : IsCan t c x') : x = x' := by sorry
