-- Prove2me | solution 1 for GlobalTheory.KeepOrth.eq_univ_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:32.295536+00:00
-- url     : https://prove2.me/submissions/8c11f8cc-95a2-498b-bad2-6136f1cec7e2

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Definitions.hex_a3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLImageBallMemNhds
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_bf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfOrthogonal
import Theorems.hex_ae.hex_11.Thm_GlobalTheory_AlgInfChar_isPreconnected_invSet
import Theorems.hex_fd.hex_4e.Thm_GlobalTheory_CuspQuot_isOpenEmbedding_val
import Theorems.hex_e3.hex_8d.Thm_GlobalTheory_ExpDeriv_expGL_add
import Theorems.hex_e0.hex_e0.Thm_GlobalTheory_ExpDeriv_expGL_zero
import Theorems.hex_fb.hex_18.Thm_GlobalTheory_GLFin_expGL_image_ball_mem_nhds
import Theorems.hex_0e.hex_67.Thm_GlobalTheory_HaarFinVol_isOpenEmbedding_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson Formalism.L2.Host
open Filter Topology GlobalTheory.HCAlpha GlobalTheory.ExpDeriv
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KeepOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.KeepOrth
theorem _root_.solution {S : Set (GL (Fin a) (Cinf E))} (h1 : 1 ∈ S) (hS : ∀ y ∈ S, ∀ X t, y * expGL X t ∈ S) :
    S = Set.univ := by
  haveI : PreconnectedSpace (GL (Fin a) (Cinf E)) := ⟨by
    rw [← (GlobalTheory.CuspQuot.isOpenEmbedding_val (E := E) (a := a)).isInducing.isPreconnected_image]
    rw [Set.image_univ]
    exact GlobalTheory.AlgInfChar.isPreconnected_invSet (E := E) (a := a)⟩
  have hn : ∀ y : GL (Fin a) (Cinf E), ∀ᶠ z in 𝓝 y, ∃ X, z = y * expGL X 1 := fun y => by
    have h := GlobalTheory.GLFin.expGL_image_ball_mem_nhds E a 1 one_pos
    have h2 : Tendsto (fun z => y⁻¹ * z) (𝓝 y) (𝓝 1) := (continuous_const_mul y⁻¹).tendsto' y 1 (inv_mul_cancel y)
    filter_upwards [h2 h] with z hz
    obtain ⟨X, -, hX⟩ := hz
    exact ⟨X, by rw [show expGL X 1 = y⁻¹ * z from hX, mul_inv_cancel_left]⟩
  refine IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩ ⟨1, h1⟩
  · filter_upwards [hn y] with z hz hzS
    obtain ⟨X, rfl⟩ := hz
    have := hS _ hzS X (-1)
    rw [mul_assoc, ← expGL_add, add_neg_cancel, expGL_zero, mul_one] at this
    exact hy this
  · filter_upwards [hn y] with z hz
    obtain ⟨X, rfl⟩ := hz
    exact hS y hy X 1
end GlobalTheory.KeepOrth
