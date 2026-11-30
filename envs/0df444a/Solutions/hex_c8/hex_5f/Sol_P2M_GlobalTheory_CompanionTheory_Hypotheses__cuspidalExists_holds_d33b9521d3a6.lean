-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__cuspidalExists_holds_d33b9521d3a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:56:30.361329+00:00
-- url     : https://prove2.me/submissions/0ae8fabd-768e-466b-a1d8-30e3860723d3

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_a5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspidalWithLabel
import Definitions.hex_e3.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleIffIrreducible
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_7d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleTransportRep
import Theorems.hex_74.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_nonempty_labelConv_884a4e1c2567
import Theorems.hex_60.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_exists_monic_irreducible_4b6ba284380d
import Theorems.hex_9b.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_isIrreducible_transportRep_d83896ad2d55
import Theorems.hex_62.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_isCuspidal_transportRep_37b7509b08da
import Theorems.hex_47.hex_5f.Thm_GlobalTheory_BI_isIrreducible_transportRep
import Theorems.hex_37.hex_da.Thm_GlobalTheory_CompanionTheory_TyFin_CuspLabel_exists_cuspidal_label
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_CompanionTheory_TyFin_simpleIffIrr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂
theorem _root_.solution : GlobalTheory.Published.CuspidalExists := by
  intro k _ _ n
  classical
  obtain ⟨C⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.nonempty_labelConv k
  obtain ⟨P, h1, h2, h3, h4⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.exists_monic_irreducible k (n + 1) (by omega)
  obtain ⟨τ, hs, hc, -⟩ := GlobalTheory.CompanionTheory.TyFin.CuspLabel.exists_cuspidal_label k C (n + 1) (by omega) P h1 h2 h3 h4
  have hI := (GlobalTheory.CompanionTheory.TyFin.simpleIffIrr.1 _ τ).1 hs
  let e := (Module.finBasis ℂ τ).equivFun
  exact ⟨_, GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.transportRep τ.ρ e,
    GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.isIrreducible_transportRep τ.ρ e hI.1 hI.2,
    GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.isCuspidal_transportRep τ hc e⟩
end GlobalTheory.CompanionTheory.Hypotheses₂
