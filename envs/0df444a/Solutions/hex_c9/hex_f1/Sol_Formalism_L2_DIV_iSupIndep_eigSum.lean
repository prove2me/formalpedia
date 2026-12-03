-- Prove2me | solution 1 for Formalism.L2.DIV.iSupIndep_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:08:04.774072+00:00
-- url     : https://prove2.me/submissions/22fd3301-e9b0-41c9-a8e2-6ba8ea1987a2

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.Col
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {op : I → Module.End K V}
namespace Formalism.L2.DIV
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) {ι : Type} (C : ι → (I → K) → Prop)
    (hex : ∀ i j, i ≠ j → ∀ x, C i x → ¬ C j x) : iSupIndep fun i => eigSum op (C i) := by
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), eigSum op (C j)) ≤ eigSum op fun x => ∃ j, j ≠ i ∧ C j x :=
    iSup₂_le fun j hj => eigSum_mono fun x hx => ⟨j, hj, hx⟩
  exact (disjoint_eigSum hc fun x hx ⟨j, hj, hx'⟩ => hex i j hj.symm x hx hx').mono_right hle
end Formalism.L2.DIV
