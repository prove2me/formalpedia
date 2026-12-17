-- Prove2me | Theorems.hex_1d.hex_53.Thm_GlobalTheory_DiffCoc_isLift_mono
-- name    : GlobalTheory.DiffCoc.isLift_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:22:00.134422+00:00
-- url     : https://prove2.me/theorems/1d539b5b-859f-5ec6-90da-ec515f6152f0
-- title:
--   Diff Coc: is Lift mono
-- statement:
--   The Diff Coc construction uses the is Lift mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceInvariantLiftsIsWeightZeroCechCocycle.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceInvariantLiftsIsWeightZeroCechCocycle.lean#L38-L41

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftsSubEqSumInvariantFields
import Definitions.hex_76.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFieldCombinationKillingFunctionsCoeffZeStatement
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceInvariantLiftsIsWeightZeroCechCocycle
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DiffCoc

theorem GlobalTheory.DiffCoc.isLift_mono {R : Type} [CommRing R] {G : Over (Sp R)} {D : R → R} {W W' : G.left.Opens} (h : W' ≤ W)
    {d : Fld G.left} (hd : IsLift G D W d) : IsLift G D W' d := by sorry
