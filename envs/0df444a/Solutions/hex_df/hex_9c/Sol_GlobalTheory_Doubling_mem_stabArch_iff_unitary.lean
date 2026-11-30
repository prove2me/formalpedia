-- Prove2me | solution 1 for GlobalTheory.Doubling.mem_stabArch_iff_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:24.285187+00:00
-- url     : https://prove2.me/submissions/90934144-4989-49f7-8334-a77dc6511c31

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_c9.hex_f9.Thm_GlobalTheory_Doubling_map_conj_proj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_AdelicU_Frames_map_cT_sigR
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
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {w : InfinitePlace F}
namespace GlobalTheory.Doubling
theorem _root_.solution (h : IsCMExt F E σ) (τ : EmbOver E w) (J : Matrix (Fin n) (Fin n) E)
    (a : GL (Fin n) (AF F ⊗[F] E)) (g : GAd σ J) :
    projArch σ J w g ∈ stabArch σ J w (bc (compInf F E w) a) ↔
      (((a⁻¹).1.map (compInf F E w)).map (infEmb τ) * infMat σ J (infProj τ) g *
        (a.1.map (compInf F E w)).map (infEmb τ))ᴴ *
      (((a⁻¹).1.map (compInf F E w)).map (infEmb τ) * infMat σ J (infProj τ) g *
        (a.1.map (compInf F E w)).map (infEmb τ)) = 1 := by
  rw [mem_stabArch, ← map_conj_proj]
  generalize (bc (compInf F E w) a)⁻¹ * AdelicU.matHom _ σ J (projArch σ J w g) * bc (compInf F E w) a = x
  change cT _ x.1 * 1 * x.1 = 1 ↔ _
  rw [← (Matrix.map_injective (infEmb_bijective h τ).1).eq_iff]
  beta_reduce
  rw [mul_one, Matrix.map_mul, Frames.map_cT_sigR h, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.Doubling
