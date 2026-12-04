-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R1.posW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:34.931483+00:00
-- url     : https://prove2.me/submissions/c1fc0116-a47a-4a4e-a242-c47fbf6d7dde

import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Theorems.hex_34.hex_74.Thm_Formalism_L2_SG_Pf_Cnt_R1_isoZeroG
import Theorems.hex_99.hex_86.Thm_Formalism_L2_SG_Pf_Cnt_R1_real_of
import Theorems.hex_58.hex_76.Thm_Formalism_L2_SG_Pf_Cnt_R1_semidefG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.SG.Pf.Cnt.R1
theorem _root_.solution {N : ℕ} (hN : 0 < N) {e y : Fin D.R.rS → (VS D).V} {z : (VS D).V} (h : Dual e y z N)
    (w : (VS D).V) (hw : IsW e y z w) (hw0 : w ≠ 0) (φ : D.host.E →+* ℂ) : 0 < (φ ((VS D).hT w w)).re := by
  have hτ : ∀ τ : D.host.E →+* ℂ, ∀ a, τ (star a) = starRingEnd ℂ (τ a) := fun τ => D.sp.cm.cmUnram.2.1 τ
  have hsemi : ∀ τ : D.host.E →+* ℂ, ∀ v, IsW e y z v → 0 ≤ (τ ((VS D).hT v v)).re := by
    intro τ v hv
    have hs := D.sp.Y_sig 0 τ
    rw [D.sp.baseSpace_signature_eq τ] at hs
    exact semidefG h hN τ (hτ τ) hs v hv
  refine lt_of_le_of_ne (hsemi φ w hw) fun h0 => hw0 ?_
  refine isoZeroG h hN φ (hτ φ) (hsemi φ) w hw ?_
  apply φ.injective
  rw [real_of φ (hτ φ) w, ← h0, Complex.ofReal_zero, map_zero]
end Formalism.L2.SG.Pf.Cnt.R1
