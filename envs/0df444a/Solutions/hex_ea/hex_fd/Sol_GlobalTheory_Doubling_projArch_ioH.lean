-- Prove2me | solution 1 for GlobalTheory.Doubling.projArch_ioH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:58.283235+00:00
-- url     : https://prove2.me/submissions/f7baeaa1-3a43-4c9c-8908-29fb4a847d87

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Doubling_mapH_ioH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (h : Q = dblGram finSumFinEquiv J)
omit [NumberField E]
namespace GlobalTheory.Doubling
theorem _root_.solution (w : InfinitePlace F) (g g' : GAd σ J) :
    projArch σ Q w (ioH _ σ h (g, g')) = ioH _ σ h (projArch σ J w g, projArch σ J w g') := by
  exact mapH_ioH h (evInf F w) g g'
end GlobalTheory.Doubling
