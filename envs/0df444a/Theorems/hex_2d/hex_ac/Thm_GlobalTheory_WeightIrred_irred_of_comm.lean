-- Prove2me | Theorems.hex_2d.hex_ac.Thm_GlobalTheory_WeightIrred_irred_of_comm
-- name    : GlobalTheory.WeightIrred.irred_of_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:24.659529+00:00
-- url     : https://prove2.me/theorems/2dac1b6c-68ab-52eb-93fa-cf9ab21fe62d
-- title:
--   Weight Irred: irred of comm
-- statement:
--   The Weight Irred construction uses the irred of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSpaceIrreducibleResidue.lean#L143-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSpaceIrreducibleResidue.lean#L143-L254

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}

theorem GlobalTheory.WeightIrred.irred_of_comm [IsDomain o] (hc : Fintype.card S.J = S.N ^ S.g)
    (hcomm : ∀ a b, S.ρ a * S.ρ b = (S.ζ ^ (S.r * S.N)) ^ (S.r • eStd S.g _ a b).val • (S.ρ b * S.ρ a))
    {F : Type} [Field F] (y : o →+* F) {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (c : T →+ ZMod S.N)
    (W : Submodule F (S.J → F)) (hW : ∀ v ∈ W, ((S.proj T c).map y).mulVec v = v)
    (hst : ∀ h ∈ S.perp T, ∀ v ∈ W, ((S.ρ h).map y).mulVec v ∈ W) :
    W = ⊥ ∨ ∀ v, ((S.proj T c).map y).mulVec v = v → v ∈ W := by sorry
