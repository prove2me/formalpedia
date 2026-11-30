-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MoyPrasadTop.moyPrasadJacquetIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:44.465601+00:00
-- url     : https://prove2.me/submissions/41cda8c3-de4a-4db5-97a8-8ec51ed9056e

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_67.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFixedMkEqOfCommute
import Definitions.hex_52.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedInjSmooth
import Definitions.hex_c1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenGx
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactParahoricSubgroupStatement
import Definitions.hex_26.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLowerStatement
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralTorusContractsLowerStatement
import Definitions.hex_95.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MoyPrasadJacquetIso
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_33.hex_bd.Thm_GlobalTheory_CompanionTheory_DepthZeroJac_fixed_inj_smooth
import Theorems.hex_29.hex_7f.Thm_GlobalTheory_CompanionTheory_JacquetCentral_exists_fixed_mk_eq_of_commute
import Theorems.hex_80.hex_5a.Thm_GlobalTheory_CompanionTheory_MoyPrasad_isOpen_Gx
import Theorems.hex_2e.hex_0a.Thm_GlobalTheory_Published_mapsTo_fixed_jacU
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_65.hex_0e.Thm_GlobalTheory_T_central_torus_contracts_lower
import Theorems.hex_5a.hex_e2.Thm_GlobalTheory_T_isCompact_parahoric_subgroup
import Theorems.hex_63.hex_23.Thm_GlobalTheory_T_parahoric_levi_unipotent_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasadTop
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
namespace GlobalTheory.CompanionTheory.MoyPrasadTop
theorem _root_.solution : GlobalTheory.Published.MoyPrasadJacquetIso := by
  intro k _ _ _ _ n s d e V _ _ π hπ
  refine ⟨mapsTo_fixed_jacU e π _, ?_, ?_⟩
  · intro v hv w hw h
    have h0 : (Submodule.Quotient.mk (v - w) : Jacquet π (unipRad k e)) = 0 := by
      rw [Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 h
    exact sub_eq_zero.1 (GlobalTheory.CompanionTheory.DepthZeroJac.fixed_inj_smooth k n s d e V π hπ.1 (v - w) (sub_mem hv hw) h0)
  · intro y hy
    obtain ⟨v, hv, hvy⟩ := GlobalTheory.CompanionTheory.JacquetCentral.exists_fixed_mk_eq_of_commute π hπ (Gx k e) (unipRad k e) (GlobalTheory.CompanionTheory.MoyPrasad.isOpen_Gx k n s d e)
      (GlobalTheory.T.isCompact_parahoric_subgroup k n s d e) (leviEmb k e) (leviEmb_mem_normalizer k e) ((Gx k e).comap (leviEmb k e))
      (fun _ hm => hm) (lowC k e) (GlobalTheory.T.parahoric_levi_unipotent_lower k n s d e)
      (fun U hU => by
        obtain ⟨t, ht, hc⟩ := GlobalTheory.T.central_torus_contracts_lower k n s d e U hU
        exact ⟨t, fun m _ => ht m, hc⟩) y hy
    exact ⟨v, hv, hvy⟩
end GlobalTheory.CompanionTheory.MoyPrasadTop
