-- Prove2me | solution 1 for GlobalTheory.EisResLineModel.eisensteinIsotropicLine_of_isWittFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:33.726962+00:00
-- url     : https://prove2.me/submissions/e1b008b5-a23f-4e2d-b4c3-320bc358eb0d

import Mathlib
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchGlue
import Definitions.hex_49.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InfiniteOfConcl_17e4a411c4f12ceb
import Theorems.hex_e7.hex_cd.Thm_GlobalTheory_EisResLineModel_hyps_inhabited
import Theorems.hex_6e.hex_04.Thm_GlobalTheory_EisResLineModel_infinite_of_concl
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c7.hex_4c.Thm_GlobalTheory_EisLineModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisResLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.EisResLineModel
theorem _root_.solution (hP : GlobalTheory.Published.EisensteinResidueLine) : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (σ : E →ₐ[F] E) (J : Matrix (Fin 2) (Fin 2) E) (x : Matrix (Fin 2) (Fin 1) E)
    (T : Set (ratPts σ J)), (∀ γ : ratPts σ J, ∃! t, t ∈ T ∧ ∃ l : (AF F ⊗[F] E)ˣ,
      (matHom _ σ J (γ * t⁻¹ : ratPts σ J).1).1 * adMat F x = l.1 • adMat F x) ∧ Infinite T := by
  obtain ⟨F, E, _, _, _, _, _, σ, J, X, Y, x, L, a, h, T, hc, hu, hJ, hW, hx, hA, h1, h2, hT⟩ := hyps_inhabited
  obtain ⟨R, hR, hl⟩ := hP F E σ hc hu 2 J hJ 0 X Y hW x hx L a hA h h1 h2 T hT
  exact ⟨F, E, _, _, _, inferInstance, _, σ, J, x, T, hT,
    infinite_of_concl 2 (fun t : T => h (t.1.1 * 1)) (fun _ => (GlobalTheory.EisLineModel.pos h1 h2).1 _) hR (hl 1)⟩
end GlobalTheory.EisResLineModel
