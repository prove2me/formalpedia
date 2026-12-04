-- Prove2me | Theorems.hex_35.hex_e0.Thm_GlobalTheory_SobolevHaar_cube_sum
-- name    : GlobalTheory.SobolevHaar.cube_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:16:36.207266+00:00
-- url     : https://prove2.me/theorems/35e0ee8f-d36f-5dd6-9d65-17bcc77f91d8
-- title:
--   Sobolev Haar: cube sum
-- statement:
--   The Sobolev Haar construction uses the cube sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevInequalityAtOneIndefiniteUnitary.lean#L75-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevInequalityAtOneIndefiniteUnitary.lean#L75-L113

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_46.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevInequalityAtOneIndefiniteUnitary
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SobolevHaar

theorem GlobalTheory.SobolevHaar.cube_sum {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Set V) (u : V)
    (hu : u ∈ A) (s : ℝ) (hs : 0 < s) : ∀ (N : ℕ) (c : Fin N → ℝ → G) (D : Fin N → V → V),
    (∀ i, Continuous (c i) ∧ c i 0 = 1 ∧ ∀ a b, c i (a + b) = c i a * c i b) →
    (∀ i, ∀ v ∈ A, D i v ∈ A) →
    ∃ (S : List V) (C : ℝ), (∀ v ∈ S, v ∈ A) ∧ 0 ≤ C ∧ ∀ Fr : V → G → ℂ, (∀ v ∈ A, Continuous (Fr v)) →
      (∀ v ∈ A, ∀ i x, HasDerivAt (fun t => Fr v (x * c i t)) (Fr (D i v) x) 0) →
      ‖Fr u 1‖ ^ 2 ≤ C * (S.map fun v => ∫ t in Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s),
        ‖Fr v (List.ofFn fun i => c i (t i)).prod‖ ^ 2).sum := by sorry
