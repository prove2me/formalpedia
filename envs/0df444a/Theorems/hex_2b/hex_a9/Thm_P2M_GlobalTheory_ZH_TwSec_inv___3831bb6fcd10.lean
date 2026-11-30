-- Prove2me | Theorems.hex_2b.hex_a9.Thm_P2M_GlobalTheory_ZH_TwSec_inv___3831bb6fcd10
-- name    : P2M_GlobalTheory_ZH_TwSec_inv___3831bb6fcd10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:15.759466+00:00
-- url     : https://prove2.me/theorems/2ba973d8-3231-48f6-9db8-916503bb06fc
-- title:
--   P2 M Global Theory ZH Tw Sec inv   3831bb6fcd10: P2 M Global Theory ZH Tw Sec inv   3831bb6fcd10
-- statement:
--   The P2 M Global Theory ZH Tw Sec inv   3831bb6fcd10 construction uses the P2 M Global Theory ZH Tw Sec inv   3831bb6fcd10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L432-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L432-L434

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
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
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
variable {Φ d α}
variable {N : ℕ} (π : Φ.Pol N) (α)
variable (d)
variable {α d}

theorem P2M_GlobalTheory_ZH_TwSec_inv___3831bb6fcd10 : (snd (Out.baseOver (Sp k)) π.PB.A ≫ π.β.inv).left ≫ (ρ π).left = 𝟙 _ := by sorry

alias «GlobalTheory».«ZH».«TwSec».«inv_ρ» := P2M_GlobalTheory_ZH_TwSec_inv___3831bb6fcd10
