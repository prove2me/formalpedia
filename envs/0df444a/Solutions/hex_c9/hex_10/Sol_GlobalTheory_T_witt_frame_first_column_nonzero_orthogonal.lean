-- Prove2me | solution 1 for GlobalTheory.T.witt_frame_first_column_nonzero_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:14.021665+00:00
-- url     : https://prove2.me/submissions/d279bc8c-7d79-4f03-955f-67d80a0bb0dd

import Mathlib
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnNonzeroOrthogonal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnNonzeroOrthogonalStatement
import Theorems.hex_3b.hex_60.Thm_GlobalTheory_AdaptedSplit_smul_add_mem_iff
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
      GlobalTheory.EisLine.IsAdapted σ J X Y L a →
      GlobalTheory.EisMidHt.firstColumn X ≠ 0 ∧
      ∀ y : Fin n → E, hE σ J (GlobalTheory.EisMidHt.firstColumn X) y = 0 → hE σ J (GlobalTheory.EisMidHt.firstColumn Y) y = 0 →
        (∀ c : E, y ≠ 0 → y + c • GlobalTheory.EisMidHt.firstColumn X ≠ 0) ∧
        ∀ c l : E, (l • (y + c • GlobalTheory.EisMidHt.firstColumn X) ∈ L ↔ l • y ∈ L ∧ (l * c) • GlobalTheory.EisMidHt.firstColumn X ∈ L) := by
  first | exact @GlobalTheory.AdaptedSplit.smul_add_mem_iff | exact GlobalTheory.AdaptedSplit.smul_add_mem_iff | (intros; apply GlobalTheory.AdaptedSplit.smul_add_mem_iff <;> assumption)
end _root_.GlobalTheory.T
