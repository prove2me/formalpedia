-- Prove2me | solution 1 for GlobalTheory.LocIntw.isIwasawaUp_arch_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:18.645621+00:00
-- url     : https://prove2.me/submissions/a920b80e-3ee0-4957-9366-22cb5b97cac0

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_ed.hex_d5.Thm_GlobalTheory_LocIntw_isIwasawaUp_of_isCompact
import Theorems.hex_0c.hex_03.Thm_GlobalTheory_LocIntw_exists_mul_arch
import Theorems.hex_93.hex_49.Thm_GlobalTheory_LocIntw_isCompact_KUpArch
import Theorems.hex_e7.hex_42.Thm_GlobalTheory_Doubling_continuous_absEw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {σ Q}
variable (hc : IsCMExt F E σ) (hI : ∀ g : GAd σ Q, ∃ p : upperParabolic (AF F) σ Q, ∃ k ∈ KUpAd σ Q, g = p * k)
include hc hI
namespace GlobalTheory.LocIntw
theorem _root_.solution (w : InfinitePlace F) : IsIwasawaUp _ σ Q (absEw F E w) (KUpArch σ Q w) :=
  isIwasawaUp_of_isCompact (continuous_absEw w) (isCompact_KUpArch hc w) (exists_mul_arch hI w)
end GlobalTheory.LocIntw
