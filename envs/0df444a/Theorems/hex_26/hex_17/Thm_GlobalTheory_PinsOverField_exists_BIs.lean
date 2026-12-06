-- Prove2me | Theorems.hex_26.hex_17.Thm_GlobalTheory_PinsOverField_exists_BIs
-- name    : GlobalTheory.PinsOverField.exists_BIs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:18:09.337315+00:00
-- url     : https://prove2.me/theorems/261796d0-c258-5a31-9713-1d60065a37a0
-- title:
--   Pins Over Field: exists BIs
-- statement:
--   The Pins Over Field construction uses the exists BIs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormalisedTupleDataOverCoefficientField.lean#L121-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormalisedTupleDataOverCoefficientField.lean#L121-L147

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValues
import Definitions.hex_7d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PbEqOfTie
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoversAtOverField
import Definitions.hex_9a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientField
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinsOverField
open GlobalTheory.CoverHalf GlobalTheory.TwistField GlobalTheory.PinnedData
open scoped nonZeroDivisors
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (i : Fin D.R.m)

theorem GlobalTheory.PinsOverField.exists_BIs (hL : R.toLevCh.Is A.μ0) (hF : R.IsFam) (M : IntermediateField ℚ ℂ)
    (hM : M = D.what₂.embLL.toRatAlgHom.fieldRange) {b : ℕ} {B₀ : Ideal (𝓞 D.host.E) → M}
    (h₀ : BIs R i M.val.toRingHom A.μ0 b B₀) (t : T0) {bad : ℕ} (hb : b ∣ bad) :
    ∃ B : Ideal (𝓞 D.host.E) → M, BIs R i M.val.toRingHom t bad B := by sorry
