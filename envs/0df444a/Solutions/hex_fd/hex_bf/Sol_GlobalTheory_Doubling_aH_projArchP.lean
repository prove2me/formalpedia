-- Prove2me | solution 1 for GlobalTheory.Doubling.aH_projArchP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:39.269126+00:00
-- url     : https://prove2.me/submissions/757ba7cf-453f-4b01-8ac1-751a1daafc74

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_ee.hex_41.Thm_GlobalTheory_Doubling_aH_mapH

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
theorem _root_.solution (w : InfinitePlace F) (p : siegelH (AF F) σ Q) :
    aH _ σ Q (projArchP w p) = unitInf F E w (aH _ σ Q p) := by
  exact aH_mapH (evInf F w) p
end GlobalTheory.Doubling
