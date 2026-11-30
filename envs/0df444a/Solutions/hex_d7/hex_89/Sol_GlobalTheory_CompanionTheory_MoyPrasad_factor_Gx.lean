-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:12:17.323861+00:00
-- url     : https://prove2.me/submissions/ea9c2ee7-155c-4677-9f03-ea3b2f06593a

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_3e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernelStatement
import Definitions.hex_a8.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriLeviUnipotentFactorStatement
import Definitions.hex_b6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLower
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_71.hex_6f.Thm_GlobalTheory_T_iwahori_levi_unipotent_factor
import Theorems.hex_c0.hex_5a.Thm_GlobalTheory_T_parahoric_unipotent_times_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad
namespace GlobalTheory.CompanionTheory.MoyPrasad
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ m ∈ (Gx k e).comap (leviEmb k e), ∃ x ∈ unipRad k e, ∃ c ∈ lowC k e, g = leviEmb k e m * x * c := by
  intro k _ _ _ _ n s d e g hg
  obtain ⟨u, hu, h, hh, rfl⟩ := GlobalTheory.T.parahoric_unipotent_times_kernel k n s d e g hg
  obtain ⟨m, hLm, x, hx, c, hc, hdec⟩ := GlobalTheory.T.iwahori_levi_unipotent_factor k n s d e h hh
  have hm : GlobalTheory.SmGL.leviEmb k e m ∈ PositivityTheory.LowerBoundConstant.Gx k e := by
    unfold PositivityTheory.LowerBoundConstant.Gx
    exact Subgroup.mem_sup_left hLm
  have hconj : (GlobalTheory.SmGL.leviEmb k e m)⁻¹ * u * GlobalTheory.SmGL.leviEmb k e m
      ∈ GlobalTheory.SmGL.unipRad k e := by
    have hn := GlobalTheory.SmGL.leviEmb_mem_normalizer k e m⁻¹
    rw [map_inv] at hn
    have h' := (Subgroup.mem_normalizer_iff.mp hn u).mp hu.1
    rwa [inv_inv] at h'
  refine ⟨m, Subgroup.mem_comap.mpr hm,
    (GlobalTheory.SmGL.leviEmb k e m)⁻¹ * u * GlobalTheory.SmGL.leviEmb k e m * x,
    mul_mem hconj hx.1, c, hc, ?_⟩
  rw [hdec]; group
end GlobalTheory.CompanionTheory.MoyPrasad
