-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagModel.pull_vb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:16.516252+00:00
-- url     : https://prove2.me/submissions/8f80c8e7-dd7a-4a77-9d18-39311796c004

import Mathlib
import Definitions.hex_d1.hex_79.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlagModelStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_5c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundleStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2a.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelStatementHolds
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
theorem _root_.solution {L : Lat ξ E} {g : ℕ} {W : Submodule Ω E} (hL : L.IsVB g W) {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
    {f : X' ⟶ X} (hd : Dominates ξ' ξ f (RingHom.id Ω)) : (L.pull ξ' f (AddMonoidHom.id E)).IsVB g W := by
  intro p' _
  obtain ⟨h, -⟩ := RegAtDom.regAt_dominates _ _ _ _ _ _ _ _ hd p'
  obtain ⟨U, hU, b, hW, hb⟩ := hL ⟨f p'.1, h⟩ (Set.mem_univ _)
  refine ⟨f ⁻¹ᵁ U, hU, b, hW, fun q' _ hq' => ?_⟩
  obtain ⟨hq, hreg, -⟩ := RegAtDom.regAt_dominates _ _ _ _ _ _ _ _ hd q'
  obtain ⟨hli, hsp⟩ := hb ⟨f q'.1, hq⟩ (Set.mem_univ _) hq'
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro e' ⟨h', e, he, he'⟩
    have he2 : e ∈ Submodule.span (regAt ξ ⟨f q'.1, hq⟩) (Set.range b) := hsp ▸ he
    have hee : e' = e := he'
    rw [hee]
    clear he he' hee
    induction he2 using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span hu
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ (⟨c.1, hreg c.1 c.2⟩ : regAt ξ' q') hu
  · refine Submodule.span_mono ?_
    intro e he
    exact ⟨hq, e, hsp ▸ Submodule.subset_span he, rfl⟩
end GlobalTheory.CompanionTheory.Ar.FlagModel
