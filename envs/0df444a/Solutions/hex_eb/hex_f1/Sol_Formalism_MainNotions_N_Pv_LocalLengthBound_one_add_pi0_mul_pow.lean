-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.one_add_pi0_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:05:00.552928+00:00
-- url     : https://prove2.me/submissions/017b389d-081b-4f06-ab9d-f1c06f4b5d3c

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution {t : LetA O n} (ht : t ∈ W.AΔ) (k : ℕ) :
    ∃ T ∈ W.AΔ, (1 + W.π₀ * t) ^ k = 1 + W.π₀ * T := by
  induction k with
  | zero => exact ⟨0, W.AΔ.zero_mem, by rw [pow_zero, mul_zero, add_zero]⟩
  | succ k ih =>
    obtain ⟨T, hT, hk⟩ := ih
    refine ⟨T + t + W.π₀ * T * t, W.AΔ.add_mem (W.AΔ.add_mem hT ht)
      (W.AΔ.mul_mem (W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W) hT) ht), ?_⟩
    rw [pow_succ, hk]
    ring
end Formalism.MainNotions.N.Pv.LocalLengthBound
