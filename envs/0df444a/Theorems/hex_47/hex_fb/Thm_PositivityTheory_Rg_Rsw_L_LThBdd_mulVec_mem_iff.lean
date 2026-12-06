-- Prove2me | Theorems.hex_47.hex_fb.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_mulVec_mem_iff
-- name    : PositivityTheory.Rg.Rsw.L.LThBdd.mulVec_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:15.780198+00:00
-- url     : https://prove2.me/theorems/47fbd494-4f34-54ff-9029-1e06eaebcbc3
-- title:
--   LTh Bdd: mul Vec mem iff
-- statement:
--   The LTh Bdd construction uses the mul Vec mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThBddB.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThBddB.lean#L77-L86

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_42.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddB
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_InertIwasawa_mulVec_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Rsw.L.LThBdd.mulVec_mem_iff {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (R : Subring A)
    {M M' : Matrix ι ι A} (hM : ∀ i j, M i j ∈ R) (hM' : ∀ i j, M' i j ∈ R) (h : M' * M = 1) (y : ι → A) :
    (∀ i, y i ∈ R) ↔ ∀ i, (M *ᵥ y) i ∈ R := by sorry
