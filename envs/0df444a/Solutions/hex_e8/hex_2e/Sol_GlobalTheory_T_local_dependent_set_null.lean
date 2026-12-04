-- Prove2me | solution 1 for GlobalTheory.T.local_dependent_set_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:35:33.876801+00:00
-- url     : https://prove2.me/submissions/5657bf94-1330-4d0a-9fbf-f874d89e9a1c

import Mathlib
import Definitions.hex_e2.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNull
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_68.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNullStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6f.hex_6e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_NonFree_null_nonfree
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 1 ≤ M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → coordW (Fv F v) b lam 1 M {X : Fin 1 → Fin M → Fv F v ⊗[F] E | LinearIndependent (Fv F v ⊗[F] E) X}ᶜ = 0 := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Free.NonFree.null_nonfree | exact GlobalTheory.CompanionTheory.WeilSiegel.Free.NonFree.null_nonfree | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Free.NonFree.null_nonfree <;> assumption)
end _root_.GlobalTheory.T
