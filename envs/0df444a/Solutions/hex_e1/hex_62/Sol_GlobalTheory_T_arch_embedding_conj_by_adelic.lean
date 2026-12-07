-- Prove2me | solution 1 for GlobalTheory.T.arch_embedding_conj_by_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:33:02.31703+00:00
-- url     : https://prove2.me/submissions/bce48eed-7739-4549-b5d5-a0e7439d1523

import Mathlib
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelic
import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelicStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_ConjArch_conj_embArch
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (y : GArch σ J w) (b : GAd σ J),
      b⁻¹ * embArch σ J w y * b = embArch σ J w ((projArch σ J w b)⁻¹ * y * projArch σ J w b) := by
  first | exact @GlobalTheory.ConjArch.conj_embArch | exact GlobalTheory.ConjArch.conj_embArch | (intros; apply GlobalTheory.ConjArch.conj_embArch <;> assumption)
end _root_.GlobalTheory.T
