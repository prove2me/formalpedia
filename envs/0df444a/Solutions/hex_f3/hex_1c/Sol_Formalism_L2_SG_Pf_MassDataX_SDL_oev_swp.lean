-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.SDL.oev_swp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:47:42.552049+00:00
-- url     : https://prove2.me/submissions/ea4838c3-9cba-4417-a8b5-d54cd463f66c

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_f9.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InclR
import Definitions.hex_c0.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSDLoc
import Theorems.hex_65.hex_34.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_swp_tmul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX Formalism.L2.SG.Pf.MassDataX.SDL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.MassDataX.SDL
theorem _root_.solution {t : Fv F v ⊗[F] E} (ht : t ∈ OEv (E := E) v) : ∃ s ∈ Sv (E := E) v, swp v s = t := by
  unfold OEv at ht
  rw [SetLike.mem_coe] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, -, rfl⟩ := hx
    refine ⟨(a : E) ⊗ₜ[F] (1 : Fv F v), Subring.subset_closure (Or.inl ⟨⟨(a : E), ⟨a, rfl⟩⟩, rfl⟩), ?_⟩
    rfl
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    exact ⟨s + s', add_mem hs hs', map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨((1 : E) ⊗ₜ[F] (c : Fv F v)) * s,
      mul_mem (Subring.subset_closure (Or.inr ⟨c, rfl⟩)) hs, ?_⟩
    rw [map_mul, swp_tmul, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
    rfl
end Formalism.L2.SG.Pf.MassDataX.SDL
