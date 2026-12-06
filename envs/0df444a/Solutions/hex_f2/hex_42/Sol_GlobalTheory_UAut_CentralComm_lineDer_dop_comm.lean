-- Prove2me | solution 1 for GlobalTheory.UAut.CentralComm.lineDer_dop_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:18:45.20834+00:00
-- url     : https://prove2.me/submissions/5650130d-a801-4472-9b81-0c1d59f18544

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Theorems.hex_ee.hex_0e.Thm_GlobalTheory_UAut_CentralComm_isSmFamily_translate
import Theorems.hex_08.hex_16.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_differentiable
import Theorems.hex_dc.hex_1e.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_foldr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_AdelicU_mem_infPts
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_72.hex_00.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_hasDerivAt
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.UAut.CentralComm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (z : List (ℝ → GAd σ J) →₀ ℂ), IsCentral σ J z →
    ∀ f : GAd σ J → ℂ, IsSm σ J f → ∀ γ : ℝ → GAd σ J, IsRealLine σ J γ →
      lineDer γ (dop z f) = dop z (lineDer γ f) := by
  intro F E _ _ _ _ _ σ n J z hz f hf γ hγ
  have hinf : ∀ s, γ s ∈ infPts σ J := fun s => by
    obtain ⟨w, τ, Z, -, h⟩ := hγ
    obtain ⟨y, e, -⟩ := h s
    exact e ▸ mem_infPts.2 (projFin_embArch _ _ _ _)
  have hu := isSmFamily_translate hf hγ
  funext g
  have e : (fun s => dop z f (g * γ s)) =
      fun s => ∑ l ∈ z.support, z l * l.foldr lineDer (fun x => f (x * γ s)) g :=
    funext fun s => (hz.2 f hf _ (hinf s) g).symm
  change deriv (fun s => dop z f (g * γ s)) 0 = ∑ l ∈ z.support, z l * l.foldr lineDer (lineDer γ f) g
  rw [e]
  refine (HasDerivAt.fun_sum fun l hl => HasDerivAt.const_mul (z l) ?_).deriv
  obtain ⟨h1, h2⟩ := hu.foldr l (hz.1 l hl)
  have h3 := (h1.differentiable g 0).hasDerivAt
  rw [congrFun h2 g] at h3
  exact h3
end GlobalTheory.UAut.CentralComm
