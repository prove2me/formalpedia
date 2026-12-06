-- Prove2me | solution 2 for GlobalTheory.EisLineModel.exists_h_levelAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:11.265412+00:00
-- url     : https://prove2.me/submissions/101bac48-bed2-41e3-ad83-662b29335a3f

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Theorems.hex_f6.hex_dc.Thm_GlobalTheory_EisLineModel_exists_h
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_Doubling_isCompact_levelAll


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
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.EisLineModel
theorem _root_.solution (hc : IsCMExt F E σ) {x y : Matrix (Fin n) (Fin 1) E} (hxy : cT (σ : E →+* E) y * J * x = 1)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (a : GL (Fin n) (AF F ⊗[F] E)) :
    ∃ h : GAd σ J → ℝ, ∀ p, ∀ l : (AF F ⊗[F] E)ˣ,
      (matHom _ σ J p).1 * adMat F x = l.1 • adMat F x → ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E l :=
  exists_h hxy (GlobalTheory.Doubling.isCompact_levelAll hc _ _ _)
end GlobalTheory.EisLineModel
