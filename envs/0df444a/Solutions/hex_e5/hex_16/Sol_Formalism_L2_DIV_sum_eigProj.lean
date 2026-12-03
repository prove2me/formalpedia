-- Prove2me | solution 1 for Formalism.L2.DIV.sum_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:25:35.15918+00:00
-- url     : https://prove2.me/submissions/c1067360-1006-48ca-ba52-d14336a7007c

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
import Theorems.hex_b7.hex_e6.Thm_Formalism_L2_Col_eigProj_apply_of_mem
import Theorems.hex_80.hex_aa.Thm_Formalism_L2_Col_eigProj_apply_of_mem_not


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
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op) {ι : Type} [Fintype ι]
    (C : ι → (I → K) → Prop) (hex : ∀ i j, i ≠ j → ∀ x, C i x → ¬ C j x) {v : V}
    (hv : v ∈ eigSum op fun x => ∃ i, C i x) : ∑ i, eigProj hc hs (C i) v = v := by
  classical
  have hle : (eigSum op fun x => ∃ i, C i x) ≤
      LinearMap.ker ((∑ i, eigProj hc hs (C i)) - LinearMap.id) := by
    refine iSup₂_le fun x hx u hu => ?_
    obtain ⟨i0, hi0⟩ := hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_eq_single i0, eigProj_apply_of_mem hc hs (eigAt_le_eigSum hi0 hu), sub_self]
    · intro j _ hj
      exact eigProj_apply_of_mem_not hc hs
        (eigAt_le_eigSum (C := fun x => ¬ C j x) (hex i0 j hj.symm x hi0) hu)
    · intro h; exact absurd (Finset.mem_univ i0) h
  have := hle hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply, sub_eq_zero] at this
  exact this
end Formalism.L2.DIV
