-- Prove2me | solution 1 for GlobalTheory.Doubling.ioH_mem_KArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:14.293291+00:00
-- url     : https://prove2.me/submissions/d660ecc7-6073-4cf3-b303-b4ac3dc35691

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_AdelicU_mem_stabArch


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
variable (σ Q)
variable {σ Q} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
omit [NumberField E]
variable (h : Q = dblGram finSumFinEquiv J)
namespace GlobalTheory.Doubling
theorem _root_.solution {w : InfinitePlace F} {b : GL (Fin n) (w.Completion ⊗[F] E)} {g g' : GArch σ J w} :
    ioH _ σ h (g, g') ∈ KArch σ Q w b ↔ g ∈ stabArch σ J w b ∧ g' ∈ stabArch σ J w b := by
  rw [mem_stabArch, mem_stabArch, mem_stabArch, matHom_ioH, ← map_inv (blkGL finSumFinEquiv),
    ← map_mul (blkGL finSumFinEquiv), ← map_mul (blkGL finSumFinEquiv), ← blkMat_one finSumFinEquiv, blkGL_mem_UJ]
  try exact Iff.rfl
end GlobalTheory.Doubling
