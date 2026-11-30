-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.exists_isLatticeFrame_isMajorantFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:21.466164+00:00
-- url     : https://prove2.me/submissions/be900ab1-0c34-4249-9853-7c21778f9c68

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_14.hex_54.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame_of_arch
import Theorems.hex_49.hex_50.Thm_GlobalTheory_AdelicU_Frames_exists_arch_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (h : IsCMExt F E σ) {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] :
    ∃ a : GL (Fin n) (AF F ⊗[F] E), IsLatticeFrame L a ∧ IsMajorantFrame σ J a := by
  choose c ε hc using exists_arch_frame h hJ
  obtain ⟨a, ha, hw⟩ := exists_isLatticeFrame_of_arch L c
  exact ⟨a, ha, fun w => ⟨ε w, by rw [hw w]; exact hc w⟩⟩
end GlobalTheory.AdelicU.Frames
