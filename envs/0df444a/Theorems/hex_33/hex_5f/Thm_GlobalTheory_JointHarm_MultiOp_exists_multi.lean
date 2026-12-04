-- Prove2me | Theorems.hex_33.hex_5f.Thm_GlobalTheory_JointHarm_MultiOp_exists_multi
-- name    : GlobalTheory.JointHarm.MultiOp.exists_multi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:46.576312+00:00
-- url     : https://prove2.me/theorems/335fe8cd-8ded-5d28-9d2a-cfa775ab8fe3
-- title:
--   Multi Op: exists multi
-- statement:
--   The Multi Op construction uses the exists multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFamilyLowLieAction.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFamilyLowLieAction.lean#L38-L52

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOperatorLowestWeightHolomorphicKTypeStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectorsStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFamilyLowLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MultiOp
variable {ι : Type} [Fintype ι] {R : Type} [Ring R] [Algebra ℂ R] {L : ι → Type} [∀ i, AddCommGroup (L i)]
  [∀ i, Module ℂ (L i)]

theorem GlobalTheory.JointHarm.MultiOp.exists_multi (U : ∀ i, L i →ₗ[ℂ] R) (hU : ∀ i j, i ≠ j → ∀ a b, Commute (U i a) (U j b)) :
    ∃ m : (⨂[ℂ] i, L i) →ₗ[ℂ] R, ∀ v, m (PiTensorProduct.tprod ℂ v) =
      Finset.univ.noncommProd (fun j => U j (v j)) (pw U hU _ _) := by sorry
