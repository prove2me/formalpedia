-- Prove2me | solution 2 for GlobalTheory.T.rational_heisenberg_translate_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:10.000748+00:00
-- url     : https://prove2.me/submissions/3433a108-a7dd-439d-97ca-46c8d327e4f6

import Mathlib
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergTranslateExists
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_90.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergTranslateExistsStatement
import Theorems.hex_f2.hex_dd.Thm_GlobalTheory_LiftHeisW_exists_ratU_heis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ w₀ : Fin m → E, ∃ γ ∈ ratU σ W.J, ∃ (a : Fin m → AE F E) (α : AE F E),
      crd H γ = Heisenberg₂ a (fun k => inclR (F := F) (AF F) (w₀ k)) α := by
  first | exact @GlobalTheory.LiftHeisW.exists_ratU_heis | exact GlobalTheory.LiftHeisW.exists_ratU_heis | (intros; apply GlobalTheory.LiftHeisW.exists_ratU_heis <;> assumption)
end _root_.GlobalTheory.T
