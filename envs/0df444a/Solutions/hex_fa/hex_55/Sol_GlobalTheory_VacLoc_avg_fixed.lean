-- Prove2me | solution 1 for GlobalTheory.VacLoc.avg_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:22.885548+00:00
-- url     : https://prove2.me/submissions/83ed9ea5-eccc-4ab3-8a34-bcaf94435190

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_8c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterCocycleTrivialNearZeroStatement
import Definitions.hex_01.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSymplecticAnnihilatorLocalFieldStatement
import Definitions.hex_a2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzBruhatSchroedingerFixedLocalFieldStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlaceStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacLoc
theorem solution : ∀ {A X : Type} [AddCommGroup A] [AddCommGroup X] [Module ℂ X] (H : AddSubgroup A)
    [Fintype (A ⧸ H)] (π : A → X →ₗ[ℂ] X), (∀ a b x, π (a + b) x = π a (π b x)) →
    ∀ x₀ : X, (∀ h ∈ H, π h x₀ = x₀) → ∀ b : A,
      π b (∑ q : A ⧸ H, π (Quotient.out q) x₀) = ∑ q : A ⧸ H, π (Quotient.out q) x₀ := by
  intro A X _ _ _ H _ π hπ x₀ hx₀ b
  have hrep : ∀ a : A, π (Quotient.out (a : A ⧸ H)) x₀ = π a x₀ := by
    intro a
    have h : -a + Quotient.out (a : A ⧸ H) ∈ H :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (a : A ⧸ H)).symm
    rw [show Quotient.out (a : A ⧸ H) = a + (-a + Quotient.out (a : A ⧸ H)) by abel, hπ, hx₀ _ h]
  rw [map_sum]
  calc ∑ q : A ⧸ H, π b (π (Quotient.out q) x₀) = ∑ q : A ⧸ H, π (b + Quotient.out q) x₀ :=
        Finset.sum_congr rfl fun q _ => (hπ _ _ _).symm
    _ = ∑ q : A ⧸ H, π (Quotient.out ((b : A ⧸ H) + q)) x₀ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        conv_rhs => rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.mk_add, hrep]
    _ = ∑ q : A ⧸ H, π (Quotient.out q) x₀ :=
        Fintype.sum_equiv (Equiv.addLeft (b : A ⧸ H)) _ _ (fun _ => rfl)
