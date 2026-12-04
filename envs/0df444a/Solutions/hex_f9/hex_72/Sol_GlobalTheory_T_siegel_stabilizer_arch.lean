-- Prove2me | solution 1 for GlobalTheory.T.siegel_stabilizer_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:34:54.967659+00:00
-- url     : https://prove2.me/submissions/6f1c3102-e094-48fe-89d5-6bdf72e7fffa

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArch
import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArchStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_Core_Rk_GraphGram_normSq_aH_mul_gramDet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (h : Q = dblGram finSumFinEquiv J) (w : InfinitePlace F) (τ : EmbOver E w) (b : GL (Fin n) (w.Completion ⊗[F] E)) (g : GArch σ J w) (p : siegelH w.Completion σ Q) (k : GArch σ Q w), k ∈ KArch σ Q w b → ioH w.Completion σ h (g, 1) = p * k → ‖infEmb τ (aH w.Completion σ Q p).1‖ ^ 2 * ‖((2 : ℂ)⁻¹ • (1 + inFrame σ J τ b g * (inFrame σ J τ b g)ᴴ)).det‖ = 1 := by
  first | exact @GlobalTheory.Core.Rk.GraphGram.normSq_aH_mul_gramDet | exact GlobalTheory.Core.Rk.GraphGram.normSq_aH_mul_gramDet | (intros; apply GlobalTheory.Core.Rk.GraphGram.normSq_aH_mul_gramDet <;> assumption)
end _root_.GlobalTheory.T
