-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.eq_zero_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:25:28.259702+00:00
-- url     : https://prove2.me/submissions/a3ef643d-67c0-4b6f-967f-db2330f79cab

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
omit [TopologicalSpace LL] [Algebra ℚ_[l] LL] [Fact l.Prime]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (hl : ¬ IsUnit (l : O))
    (o : O) (h : ∀ n, o ∈ Ideal.span {(l : O) ^ n}) : o = 0 := by
  have hI : Ideal.span {(l : O)} ≠ ⊤ := fun h' => hl (Ideal.span_singleton_eq_top.1 h')
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {(l : O)}) hI
  have hmem : o ∈ ⨅ i : ℕ, Ideal.span {(l : O)} ^ i :=
    (Submodule.mem_iInf _).2 fun i => by
      rw [Ideal.span_singleton_pow]
      exact h i
  rw [hK] at hmem
  exact (Submodule.mem_bot O).1 hmem
end GlobalTheory.PowerImageOpen
