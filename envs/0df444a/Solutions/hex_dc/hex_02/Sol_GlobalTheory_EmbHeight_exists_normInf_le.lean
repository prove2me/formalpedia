-- Prove2me | solution 1 for GlobalTheory.EmbHeight.exists_normInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:47:50.646263+00:00
-- url     : https://prove2.me/submissions/1fdcaf4d-5f68-4d8b-a47d-bc549a682f25

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Theorems.hex_7e.hex_c5.Thm_GlobalTheory_EmbHeight_exists_opNorm_le
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.EmbHeight
theorem _root_.solution (w : InfinitePlace F) (J : Matrix n m (w.Completion ⊗[F] E))
    (P : Matrix m n (w.Completion ⊗[F] E)) (K : Matrix n n (w.Completion ⊗[F] E)) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ ∀ (x : Matrix m m (w.Completion ⊗[F] E)) (h : ℝ≥0), 1 ≤ h → normInf F w x ≤ h →
      normInf F w (J * x * P + K) ≤ c * h := by
  classical
  have hτ : ∀ τ : EmbOver E w, ∃ c : ℝ≥0, ∀ (x : Matrix m m ℂ) (h : ℝ≥0), 1 ≤ h → opNorm x ≤ h →
      opNorm (J.map (infEmb τ) * x * P.map (infEmb τ) + K.map (infEmb τ)) ≤ c * h :=
    fun τ => GlobalTheory.EmbHeight.exists_opNorm_le _ _ _
  choose c hc using hτ
  refine ⟨max 1 (Finset.univ.sup c), le_max_left _ _, fun x h h1 hx => ?_⟩
  rw [normInf_le_iff] at hx ⊢
  intro τ
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
  refine (hc τ _ h h1 (hx τ)).trans ?_
  gcongr
  exact (Finset.le_sup (Finset.mem_univ τ)).trans (le_max_right _ _)
end GlobalTheory.EmbHeight
