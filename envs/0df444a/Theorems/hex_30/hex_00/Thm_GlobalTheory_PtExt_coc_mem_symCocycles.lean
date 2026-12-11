-- Prove2me | Theorems.hex_30.hex_00.Thm_GlobalTheory_PtExt_coc_mem_symCocycles
-- name    : GlobalTheory.PtExt.coc_mem_symCocycles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:48:08.812315+00:00
-- url     : https://prove2.me/theorems/300022ce-a4ae-56ae-9f9a-309a0eff92a6
-- title:
--   Pt Ext: coc mem sym Cocycles
-- statement:
--   The Pt Ext construction uses the coc mem sym Cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedPresentationCocycleMemBialgebraSymmetr.lean#L14-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedPresentationCocycleMemBialgebraSymmetr.lean#L14-L90

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleTensorLiftApplyEqTwoPointValueStatement
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Algebra.TensorProduct

theorem GlobalTheory.PtExt.coc_mem_symCocycles (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R)
    (t : G.TorsionTower A) (c : primDR A) (d : Dat t c) (hg : IsSymCoc d.g) (n : ℕ) :
    d.coc n ∈ symCocycles R (G.A n) := by sorry
