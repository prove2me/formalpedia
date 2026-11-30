-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.gam_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:39.149147+00:00
-- url     : https://prove2.me/submissions/f3842b9d-fd04-42aa-a881-dfe1ccd25da5

import Mathlib
import Definitions.hex_d2.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SummandLocalization
import Definitions.hex_fd.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OrthProjectionOfMemCompl
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_59.hex_5e.Thm_Formalism_L2_SG_Pf_G6_toDisc_surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
namespace Formalism.L2.SG.Pf.OrthogonalProjections
theorem _root_.solution (hG : Good hc M T 𝔭 Λ) {x : V} (hx : x ∈ Λ) :
    gam hG (Submodule.Quotient.mk ⟨prO hc x, hG.iU x hx⟩) =
      Submodule.Quotient.mk ⟨prO hc.symm x, hG.iW x hx⟩ := by
  have h1 : (Submodule.Quotient.mk ⟨prO hc x, hG.iU x hx⟩ : DiscMod h U M 𝔭) =
      toDisc h hc M Λ 𝔭 hG.iU ⟨x, hx⟩ := rfl
  have h2 : (Submodule.Quotient.mk ⟨prO hc.symm x, hG.iW x hx⟩ : DiscMod h (orthK h U) T 𝔭) =
      toDisc h hc.symm T Λ 𝔭 hG.iW ⟨x, hx⟩ := rfl
  rw [h1, h2, ← LinearMap.quotKerEquivOfSurjective_apply_mk (toDisc h hc M Λ 𝔭 hG.iU)
    (toDisc_surj h hc M Λ 𝔭 hG.iU hG.oU)]
  simp only [gam, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl
end Formalism.L2.SG.Pf.OrthogonalProjections
