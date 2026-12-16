-- Prove2me | solution 1 for GlobalTheory.T.exists_coprime_mul_prime_pow_mem_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:37:50.096752+00:00
-- url     : https://prove2.me/submissions/afe9aa21-dfef-4814-909c-216726d0f5bc

import Mathlib
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulPrimePowMemConductor
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulPrimePowMemConductorStatement
import Theorems.hex_e4.hex_02.Thm_GlobalTheory_HilbFam_CondNumber_exists_mem_condQ
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open IsDedekindDomain
open GlobalTheory.CMVal (OF Af lattice IsBaseCond IsFinSetSplitPlacesCoprimeConductor condQ hatO)
open GlobalTheory.LatVal (OneOver)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (a0)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) (𝔣 : Ideal (OF E)) (Q : Finset (HeightOneSpectrum (OF E))), l.Prime → IsBaseCond 𝔣 → (∀ q ∈ Q, (l : OF E) ∉ q.asIdeal) → ∃ M : ℕ, ¬ l ∣ M ∧ ((M * l ^ a0 𝔣 l : ℕ) : OF E) ∈ condQ 𝔣 Q := by
  first | exact @GlobalTheory.HilbFam.CondNumber.exists_mem_condQ | exact GlobalTheory.HilbFam.CondNumber.exists_mem_condQ | (intros; apply GlobalTheory.HilbFam.CondNumber.exists_mem_condQ <;> assumption)
end _root_.GlobalTheory.T
