-- Prove2me | solution 1 for MarkovProcess.MixedPastFuture.orderedSplitToCutCoordinates_splitFinitePath_restrictPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T12:50:06.483978+00:00
-- url     : https://prove2.me/submissions/75d22034-dd82-4a06-b457-0e2e694bba14

import Definitions.hex_6b.hex_bc.Def_MarkovProcess_V3H_DenseTime_PhysicalReindex_4ed652de
import Definitions.hex_51.hex_d0.Def_MarkovProcess_V3H_FiniteTime_DenseTimeFiniteShift_11c70184
import Definitions.hex_2f.hex_ac.Def_MarkovProcess_V3H_FiniteTime_KernelMixedPullback_8cf93300
import Definitions.hex_7b.hex_26.Def_MarkovProcess_V3H_Path_DenseFiltration_62a9879d
import Definitions.hex_9c.hex_57.Def_MarkovProcess_V3H_Restart_MixedPastFuture_e5e8ccdc
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.LocallyFinite
import Theorems.hex_4c.hex_1a.Thm_MarkovProcess_MixedPastFuture_cutOrderedPhysicalTimes_initialSegment
import Theorems.hex_66.hex_de.Thm_MarkovProcess_MixedPastFuture_cutOrderedPhysicalTimes_relativeFinalSegment
import Theorems.hex_03.hex_e4.Thm_MarkovProcess_MixedPastFuture_cutPastOrderedPhysicalTimes_last
import Theorems.hex_b0.hex_f8.Thm_MarkovProcess_MixedPastFuture_cutPastOrderedPhysicalTimes_pastCutOrderIndex

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Mixed past-future coordinates and the cut factorization

This file merges the following former modules, one section each:

* `MixedPastFutureCoordinates`: Finite coordinates mixing a rational past and shifted future
* `MixedPastFutureCutCoordinates`: Finite mixed coordinates split at their rational terminal time
* `MixedPastFutureCutFactorization`: Factoring finite mixed past/future coordinates at a rational cut
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

namespace MarkovProcess

section MixedPastFutureCoordinates

open MeasureTheory


noncomputable section

namespace MixedPastFuture



































variable {alpha : Type*} [MeasurableSpace alpha]



end MixedPastFuture

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]











variable [MeasurableSpace alpha] [BorelSpace alpha]



end ContinuousPath

namespace ContinuousPath

variable {alpha : Type*} [PseudoMetricSpace alpha]



end ContinuousPath
end

end MixedPastFutureCoordinates

section MixedPastFutureCutCoordinates

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace MixedPastFuture

noncomputable section











































































variable {alpha : Type*}





variable [MeasurableSpace alpha]



















end
end MixedPastFuture

namespace SubMarkovKernelSemigroup
namespace IsConservative





end IsConservative
end SubMarkovKernelSemigroup

end MixedPastFutureCutCoordinates

section MixedPastFutureCutFactorization

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace SubMarkovKernelSemigroup
namespace IsConservative



end IsConservative
end SubMarkovKernelSemigroup

end MixedPastFutureCutFactorization

end MarkovProcess


open MarkovProcess
open MarkovProcess.MixedPastFuture
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Mixed past-future coordinates and the cut factorization

This file merges the following former modules, one section each:

* `MixedPastFutureCoordinates`: Finite coordinates mixing a rational past and shifted future
* `MixedPastFutureCutCoordinates`: Finite mixed coordinates split at their rational terminal time
* `MixedPastFutureCutFactorization`: Factoring finite mixed past/future coordinates at a rational cut
-/




open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory













































































variable {alpha : Type*}





variable [MeasurableSpace alpha]











namespace MarkovProcess.MixedPastFuture

end MarkovProcess.MixedPastFuture
open MarkovProcess.MixedPastFuture
theorem solution
    {alpha : Type*} (S : DenseTime)
    (I : Finset (Set.Iic S ⊕ DenseTime)) :
    orderedSplitToCutCoordinates (alpha := alpha) S I ∘
          SubMarkovKernelSemigroup.splitFinitePath ∘
          FiniteOrderedTimes.restrictPath (cutOrderEmbedding S I) =
      splitAugmentedAbsolute S I ∘
        SubMarkovKernelSemigroup.orderedPathToFiniteSet
          (absolutePhysicalFinsetWithTerminal S I) := by
  funext path
  apply Prod.ext
  · funext r
    change path _ = path _
    apply congrArg path
    apply (SubMarkovKernelSemigroup.finiteSetTimes
      (absolutePhysicalFinsetWithTerminal S I)).injective
    rw [show
      (SubMarkovKernelSemigroup.finiteSetTimes
        (absolutePhysicalFinsetWithTerminal S I))
          (cutOrderEmbedding S I
            (cutIndexOrderIso (pastPredecessorCard S I)
              (positiveFutureFinset S I).card
              (Fin.castAdd (positiveFutureFinset S I).card (pastCutOrderIndex S I r)))) =
        cutOrderedPhysicalTimes S I
          (cutIndexOrderIso (pastPredecessorCard S I)
            (positiveFutureFinset S I).card
            (Fin.castAdd (positiveFutureFinset S I).card (pastCutOrderIndex S I r))) by
      rfl]
    change FiniteOrderedTimes.initialSegment
        (cutOrderedPhysicalTimes S I) (pastCutOrderIndex S I r) =
      (SubMarkovKernelSemigroup.finiteSetTimes
        (absolutePhysicalFinsetWithTerminal S I))
          (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl).symm
            ⟨DenseTime.castOrderEmbedding r, _⟩)
    rw [cutOrderedPhysicalTimes_initialSegment,
      cutPastOrderedPhysicalTimes_pastCutOrderIndex]
    change DenseTime.castOrderEmbedding r =
      (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl)
        (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl).symm
          ⟨DenseTime.castOrderEmbedding r, _⟩) :
        absolutePhysicalFinsetWithTerminal S I)
    rw [OrderIso.apply_symm_apply]
  · funext t
    change path _ = path _
    apply congrArg path
    apply (SubMarkovKernelSemigroup.finiteSetTimes
      (absolutePhysicalFinsetWithTerminal S I)).injective
    rw [show
      (SubMarkovKernelSemigroup.finiteSetTimes
        (absolutePhysicalFinsetWithTerminal S I))
          (cutOrderEmbedding S I
            (cutIndexOrderIso (pastPredecessorCard S I)
              (positiveFutureFinset S I).card
              (Fin.natAdd (pastPredecessorCard S I + 1)
                (positiveFutureOrderIndex S I t)))) =
        cutOrderedPhysicalTimes S I
          (cutIndexOrderIso (pastPredecessorCard S I)
            (positiveFutureFinset S I).card
            (Fin.natAdd (pastPredecessorCard S I + 1)
              (positiveFutureOrderIndex S I t))) by
      rfl]
    change cutOrderedPhysicalTimes S I
        (cutIndexOrderIso (pastPredecessorCard S I)
          (positiveFutureFinset S I).card
          (Fin.natAdd (pastPredecessorCard S I + 1) (positiveFutureOrderIndex S I t))) =
      (SubMarkovKernelSemigroup.finiteSetTimes
        (absolutePhysicalFinsetWithTerminal S I))
          (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl).symm
            ⟨DenseTime.castOrderEmbedding (S + t), _⟩)
    have hcut : cutOrderedPhysicalTimes S I
        (cutIndexOrderIso (pastPredecessorCard S I)
          (positiveFutureFinset S I).card
          (Fin.castAdd (positiveFutureFinset S I).card
            (Fin.last (pastPredecessorCard S I)))) =
        DenseTime.castOrderEmbedding S := by
      change FiniteOrderedTimes.initialSegment
        (cutOrderedPhysicalTimes S I) (Fin.last (pastPredecessorCard S I)) = _
      rw [cutOrderedPhysicalTimes_initialSegment, cutPastOrderedPhysicalTimes_last]
    have hrelative :
        cutOrderedPhysicalTimes S I
            (cutIndexOrderIso (pastPredecessorCard S I)
              (positiveFutureFinset S I).card
              (Fin.natAdd (pastPredecessorCard S I + 1)
                (positiveFutureOrderIndex S I t))) -
          DenseTime.castOrderEmbedding S = DenseTime.castOrderEmbedding t := by
      rw [← hcut,
        ← FiniteOrderedTimes.relativeFinalSegment_apply,
        cutOrderedPhysicalTimes_relativeFinalSegment,
        positiveFutureOrderedPhysicalTimes_positiveFutureOrderIndex]
    have hle : DenseTime.castOrderEmbedding S ≤
        cutOrderedPhysicalTimes S I
          (cutIndexOrderIso (pastPredecessorCard S I)
            (positiveFutureFinset S I).card
            (Fin.natAdd (pastPredecessorCard S I + 1)
              (positiveFutureOrderIndex S I t))) := by
      rw [← hcut]
      apply (cutOrderedPhysicalTimes S I).monotone
      apply (cutIndexOrderIso
        (pastPredecessorCard S I) (positiveFutureFinset S I).card).monotone
      apply Fin.mk_le_mk.mpr
      change pastPredecessorCard S I ≤
        pastPredecessorCard S I + 1 + (positiveFutureOrderIndex S I t).val
      omega
    have habsolute : cutOrderedPhysicalTimes S I
        (cutIndexOrderIso (pastPredecessorCard S I)
          (positiveFutureFinset S I).card
          (Fin.natAdd (pastPredecessorCard S I + 1)
            (positiveFutureOrderIndex S I t))) =
        DenseTime.castOrderEmbedding (S + t) := by
      calc
        _ = DenseTime.castOrderEmbedding t + DenseTime.castOrderEmbedding S :=
          (tsub_eq_iff_eq_add_of_le hle).mp hrelative
        _ = DenseTime.castOrderEmbedding S + DenseTime.castOrderEmbedding t :=
          add_comm _ _
        _ = DenseTime.castOrderEmbedding (S + t) :=
          (DenseTime.castOrderEmbedding_add S t).symm
    rw [habsolute]
    change DenseTime.castOrderEmbedding (S + t) =
      (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl)
        (((absolutePhysicalFinsetWithTerminal S I).orderIsoOfFin rfl).symm
          ⟨DenseTime.castOrderEmbedding (S + t), _⟩) :
        absolutePhysicalFinsetWithTerminal S I)
    rw [OrderIso.apply_symm_apply]
