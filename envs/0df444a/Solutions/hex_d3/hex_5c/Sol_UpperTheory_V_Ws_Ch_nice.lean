-- Prove2me | solution 1 for UpperTheory.V.Ws.Ch.nice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:01:26.973847+00:00
-- url     : https://prove2.me/submissions/4d9559c8-5157-4576-a8b6-3d7064d48991

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite
import Theorems.hex_82.hex_ed.Thm_UpperTheory_V_Pr_nicePrimeEx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Ch
namespace UpperTheory.V.Ws.Ch
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (ϖ : R) (hϖ : ϖ ∈ maximalIdeal R) (N : ℕ)
    (hN : 1 ≤ N) {ι κ : Type} [Finite ι] [Finite κ] (a : ι → Ideal R) (b : κ → Ideal R)
    (ha : ∀ i, ringKrullDim (R ⧸ a i) < N)
    (hb : ∀ k, ∀ q : Ideal R, q.IsPrime → b k ≤ q → (∀ i, ¬ a i ≤ q) → ringKrullDim (R ⧸ q) < N)
    (I : Ideal R) (hI : ((N + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)) :
    ∃ p : Ideal R, p.IsPrime ∧ I ≤ p ∧ ringKrullDim (R ⧸ p) = 1 ∧ ϖ ∈ p ∧ (∀ i, ¬ a i ≤ p) ∧ ∀ k, ¬ b k ≤ p := by
  let T := Σ k : κ, {q : Ideal R // q ∈ (b k).minimalPrimes ∧ ∀ i, ¬ a i ≤ q}
  haveI : ∀ k : κ, Finite {q : Ideal R // q ∈ (b k).minimalPrimes ∧ ∀ i, ¬ a i ≤ q} := fun k =>
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing R (b k)).subset
      (fun q hq => hq.1)).to_subtype
  haveI : Finite T := inferInstance
  let c : ι ⊕ T → Ideal R := Sum.elim a (fun t => t.2.1)
  have hc : ∀ j, UpperTheory.V.Pr.qdim (c j) < N := by
    rintro (i | ⟨k, q, hq, hqa⟩)
    · exact ha i
    · exact hb k q hq.1.1 hq.1.2 hqa
  obtain ⟨p, hp, hIp, hd, hϖp, hav⟩ := UpperTheory.V.Pr.nicePrimeEx R ϖ hϖ N hN (ι ⊕ T) c hc I hI
  refine ⟨p, hp, hIp, hd, hϖp, fun i => hav (Sum.inl i), fun k hk => ?_⟩
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hk
  by_cases hqa : ∀ i, ¬ a i ≤ q
  · exact hav (Sum.inr ⟨k, q, hq, hqa⟩) hqp
  · push_neg at hqa
    obtain ⟨i, hi⟩ := hqa
    exact hav (Sum.inl i) (hi.trans hqp)
end UpperTheory.V.Ws.Ch
