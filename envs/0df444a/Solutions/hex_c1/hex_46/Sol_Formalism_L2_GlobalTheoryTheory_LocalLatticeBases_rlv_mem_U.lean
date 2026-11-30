-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_mem_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:23:01.795263+00:00
-- url     : https://prove2.me/submissions/29b238ee-c76e-4b2b-87d2-1e2360f133bf

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F))
    (η η' : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hη : ∀ v', v' ≠ v → bc (prV (E := E) v') η.1 = 1) (hη' : ∀ v', v' ≠ v → bc (prV (E := E) v') η'.1 = 1)
    (κ κ' : S.U) (hv : bc (prV (E := E) v) (η.1 * κ.1 * η'.1 * κ'.1) ∈ S.Uloc v) :
    η.1 * κ.1 * η'.1 * κ'.1 ∈ S.U := by
  have hκ := (S.U_eq _).1 κ.2
  have hκ' := (S.U_eq _).1 κ'.2
  rw [S.U_eq]
  refine ⟨mul_mem (mul_mem (mul_mem η.2 hκ.1) η'.2) hκ'.1, fun v' => ?_⟩
  by_cases h : v' = v
  · subst h; exact hv
  · rw [map_mul, map_mul, map_mul, hη v' h, hη' v' h, one_mul, mul_one]
    exact mul_mem (hκ.2 v') (hκ'.2 v')
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
