-- Prove2me | Theorems.hex_3e.hex_45.Thm_GroundTheory_Global_Elliptic_classGroup_smul_ellOf
-- name    : GroundTheory.Global.Elliptic.classGroup_smul_ellOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:01.741475+00:00
-- url     : https://prove2.me/theorems/3e459bcc-a156-51ae-9008-60c780b6fa06
-- title:
--   Elliptic: class Group smul ell Of
-- statement:
--   The Elliptic construction uses the class Group smul ell Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L217-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L217-L230

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
attribute [instance] CMCurve.isElliptic
variable {K}
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.classGroup_smul_ellOf (L L' : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (hL' : latticeEnd L' = cmRing σ) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : L'.lattice = idealLattice σ ↑𝔞⁻¹ * L.lattice) :
    (ellMulAction σ hK).smul (ClassGroup.mk K 𝔞) (ellOf σ L hL) = ellOf σ L' hL' := by sorry
