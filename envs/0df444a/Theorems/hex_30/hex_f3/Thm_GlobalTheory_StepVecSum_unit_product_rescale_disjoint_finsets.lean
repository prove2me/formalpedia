-- Prove2me | Theorems.hex_30.hex_f3.Thm_GlobalTheory_StepVecSum_unit_product_rescale_disjoint_finsets
-- name    : GlobalTheory.StepVecSum.unit_product_rescale_disjoint_finsets
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:28:18.108004+00:00
-- url     : https://prove2.me/theorems/30f30eae-43a9-5f6d-8ce3-9aace6e078b6
-- title:
--   Step Vec Sum: unit product rescale disjoint finsets
-- statement:
--   The Step Vec Sum construction uses the unit product rescale disjoint finsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitProductRescaleDisjointFinsets.lean#L184-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitProductRescaleDisjointFinsets.lean#L184-L192

import Mathlib
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitProductRescaleDisjointFinsets
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_ec.Thm_GlobalTheory_StepVecLaw_unit_product_rescale_disjoint_finsets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepVecSum

theorem GlobalTheory.StepVecSum.unit_product_rescale_disjoint_finsets {ι : Type} [DecidableEq ι] {Pg Q : Finset ι} (hd : Disjoint Pg Q) (l : ℂˣ) (c a x y z w : ι → ℂˣ)
    (hg : ∀ i ∈ Pg, c i = x i) (hq : ∀ i ∈ Q, c i = (y i)⁻¹) (hw : ∀ i ∈ Q, w i = y i * (z i)⁻¹) :
    (l * (∏ i ∈ Pg, a i) * ∏ i ∈ Q, (z i)⁻¹)⁻¹ * (∏ i ∈ Pg ∪ Q, c i) * ∏ i ∈ Q, w i =
      (l * ∏ i ∈ Pg, a i)⁻¹ * ∏ i ∈ Pg, x i := by sorry
