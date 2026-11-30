-- Prove2me | Theorems.hex_20.hex_49.Thm_GlobalTheory_PureZero_sec_eq_zero_of_dim_zero
-- name    : GlobalTheory.PureZero.sec_eq_zero_of_dim_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:22.653924+00:00
-- url     : https://prove2.me/theorems/2049b630-e435-561e-9bf8-0532810091b0
-- title:
--   Pure Zero: sec eq zero of dim zero
-- statement:
--   The Pure Zero construction uses the sec eq zero of dim zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureEqZeroOfVanishingOnTorsion.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureEqZeroOfVanishingOnTorsion.lean#L34-L60

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_ce.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPowerStatement
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_cc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureEqZeroOfVanishingOnTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.PureZero

theorem GlobalTheory.PureZero.sec_eq_zero_of_dim_zero {K : Type} [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (hg : P.g = 0)
    {M : LB (Out.baseOver (Sp K) ⊗ P.A).left} (s : M.Sec)
    (hs : ¬ ⊤ ≤ (Out.ptSecT P.A (1 : Out.baseOver (Sp K) ⟶ P.A)).left ⁻¹ᵁ Out.nonzeroLocus s) (j : M.ι) :
    s.f j = 0 := by sorry
