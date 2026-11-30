-- Prove2me | solution 1 for GlobalTheory.Doubling.comp_conjUnit_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:08:53.369175+00:00
-- url     : https://prove2.me/submissions/14437ae8-06f9-48af-8c4b-f9b0ed98e882

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq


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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))
namespace GlobalTheory.Doubling
theorem _root_.solution {μ : (AE D)ˣ →* Circle} {k : ℕ} (h : ResEta D μ k) :
    μ.comp (conjUnit D.sp.cm.sig) = μ⁻¹ := by
  obtain ⟨⟨η, hη⟩, h⟩ := h
  refine MonoidHom.ext fun x => eq_inv_of_mul_eq_one_right ?_
  have h1 := h η hη (Units.map (Algebra.norm (AF D.host.F) : AE D →* AF D.host.F) x)
  rw [hη.2.2.1, one_pow] at h1
  rw [MonoidHom.comp_apply, ← map_mul, ← h1]
  exact congrArg μ (Units.ext (algebraMap_norm_eq (isCMExt_host D) x.1).symm)
end GlobalTheory.Doubling
