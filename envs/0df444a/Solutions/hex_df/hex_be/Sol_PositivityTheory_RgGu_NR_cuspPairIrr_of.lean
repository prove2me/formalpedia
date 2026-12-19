-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.cuspPairIrr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:19:27.509849+00:00
-- url     : https://prove2.me/submissions/da2fdd66-76d5-4b4c-947f-b60d2e1cb9cb

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e1.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairSubGeneric
import Definitions.hex_7e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReducibleCuspidalPairNongenericSubquotientStatement
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_d8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPair
import Theorems.hex_00.hex_f0.Thm_PositivityTheory_RgGu_NR_CuspPair_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_e2.hex_d0.Thm_GlobalTheory_CompanionTheory_CuspPairSub_nu_one_ne
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_53.hex_97.Thm_GlobalTheory_LocGL_isGeneric_iff_isGenericFor
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_35.hex_8d.Thm_GlobalTheory_T_reducible_cuspidal_pair_nongeneric_subquotient
import Theorems.hex_77.hex_99.Thm_GlobalTheory_Whittaker_isGeneric_iff_isGenericFor
import Theorems.hex_dc.hex_40.Thm_PositivityTheory_rg_gu_whit_whitRankIrr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg Zc
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open CuspPair
namespace PositivityTheory.RgGu.NR
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h : GlobalTheory.BZSeg.NuPair k) : GlobalTheory.BZSeg.CuspPairIrr k := by
  intro x y N hd hx hy h1 h2
  by_contra hred
  obtain ⟨ψ, hc, hψ⟩ := exists_continuous_addChar_ne_one k
  obtain ⟨τ, hτ, hg⟩ := GlobalTheory.T.reducible_cuspidal_pair_nongeneric_subquotient k (PositivityTheory.rg.gu.whit.whitRankIrr k) ψ hc hψ x y N hd hx hy hred
  have hng : ¬ IsGeneric τ.ρ := fun hG => hg ((isGeneric_iff_isGenericFor hc hψ τ.ρ).1 hG)
  obtain ⟨α, β, β', hd1, hd2, hα, hβ, hββ, j1, j2⟩ := h N τ.V τ.ρ τ.smooth τ.irr hng
  have hp1 : ∀ a, 0 < (![α, β] a).1 := Fin.forall_fin_two.2 ⟨hα, hβ⟩
  have hp2 : ∀ a, 0 < (![β', α.nu 1] a).1 := Fin.forall_fin_two.2 ⟨hββ ▸ hβ, hα⟩
  have c1 := key hx hy hd τ.ρ hτ _ hd1 hp1 j1
  have c2 := key hx hy hd τ.ρ hτ _ hd2 hp2 j2
  have e0 : ∀ {a b c d : IrrGL k}, ![a, b] = ![c, d] → a = c ∧ b = d := fun h =>
    ⟨congrFun h 0, congrFun h 1⟩
  rcases c1 with c1 | c1 <;> obtain ⟨rfl, -⟩ := e0 c1
  · rcases c2 with c2 | c2 <;> obtain ⟨-, h3⟩ := e0 c2
    · exact h1 h3.symm
    · exact GlobalTheory.CompanionTheory.CuspPairSub.nu_one_ne hx.1 h3
  · rcases c2 with c2 | c2 <;> obtain ⟨-, h3⟩ := e0 c2
    · exact GlobalTheory.CompanionTheory.CuspPairSub.nu_one_ne hy.1 h3
    · exact h2 h3.symm
end PositivityTheory.RgGu.NR
