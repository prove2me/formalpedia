-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.inf_fixS_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:59.111776+00:00
-- url     : https://prove2.me/submissions/1cdf2fa8-4929-4abd-9940-2d3c9c14af75

import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Definitions.hex_7e.hex_a7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityRatioHolds
import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Theorems.hex_3d.hex_ab.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_extHom_apply
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_f1.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_extOf_apply
import Theorems.hex_7f.hex_80.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_res_spec
import Theorems.hex_39.hex_54.Thm_P2M_Formalism_HermitianLattices_Ext_L3_SplitBAux_extOf_x__7113d86d152c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (S : VecSplit h h') (M : Submodule (𝓞 K) V) :
    autSub h M ⊓ fixS S.x₀ = (autExt S M).map (extHom S) := by
  ext g
  constructor
  · rintro ⟨hg, hx⟩
    have hx' : g S.x₀ = S.x₀ := hx
    have e : extHom S (SplitBAux.res S g hg.1 hx') = g := by
      ext v
      obtain ⟨c, a, rfl⟩ := S.cover v
      rw [extHom_apply, SplitBAux.extOf_apply, SplitBAux.res_spec, map_add, map_smul, hx']
    refine ⟨SplitBAux.res S g hg.1 hx', ?_, e⟩
    change extHom S _ ∈ autSub h M
    rw [e]
    exact hg
  · rintro ⟨g', hg', rfl⟩
    exact ⟨hg', SplitBAux.extOf_x₀ S g'⟩
end Formalism.HermitianLattices.Ext.L3.LIOrb
