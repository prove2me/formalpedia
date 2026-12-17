-- Prove2me | solution 1 for PositivityTheory.PrwZar.quasiInverseR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:39.452352+00:00
-- url     : https://prove2.me/submissions/c79e3ef0-a444-4403-84a0-6da736956d53

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_79.hex_9f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KilledAnyOf
import Definitions.hex_74.hex_64.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCore
import Definitions.hex_db.hex_25.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolFibreIsogAny
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfFiniteFibresStatement
import Definitions.hex_52.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfFibresFiniteStatement
import Definitions.hex_93.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlatStatement
import Definitions.hex_95.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlatStatement
import Definitions.hex_9b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpiOfFiniteFlatStatement
import Definitions.hex_53.hex_c7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
import Theorems.hex_5b.hex_0b.Thm_PositivityTheory_PrwZar_qi_isMonHom_id_pow
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_b1.hex_ef.Thm_GlobalTheory_T_epi_of_finite_flat
import Theorems.hex_51.hex_c4.Thm_GlobalTheory_T_factor_through_finite_flat
import Theorems.hex_a7.hex_94.Thm_GlobalTheory_T_finite_of_finite_fibres
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_T_flat_of_fibres_finite
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_T_kernel_finite_flat
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open PositivityTheory PositivityTheory.PrwZar
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Ar.GR
namespace PositivityTheory.PrwZar
theorem _root_.solution (h1 : PolFibreIsogAny) (h5 : KilledAny) : QuasiInverseR := by
  intro C _ _ v R _ _ hv A B _ _ P l g hA hB hgA hgB h₁ h₂ hp
  have hm : IsMonHom l := hp.1
  have fib := h1 C v R hv A B P l g hA hB hgA hgB h₁ h₂ hp
  obtain ⟨hf, hs⟩ := GlobalTheory.T.finite_of_finite_fibres R A B l hA hB hm fun Ω _ _ s => ⟨(fib Ω s).1, (fib Ω s).2.2⟩
  have := hA.comm
  have := hA.smooth
  have := hB.smooth
  have hfl : Flat l.left := GlobalTheory.T.flat_of_fibres_finite R A B l inferInstance inferInstance inferInstance hf
    fun Ω _ _ s => (fib Ω s).2.1
  obtain ⟨F, _, _, h, hsub, hker⟩ := GlobalTheory.T.kernel_finite_flat R A B l hA hB hm hf hfl
  obtain ⟨n, hn, hk⟩ := h5 C v R hv A F h hsub
  obtain ⟨g, hg, e⟩ := GlobalTheory.T.factor_through_finite_flat R A B A l (𝟙 A ^ n) hm (qi_isMonHom_id_pow A n) hfl hs inferInstance
    fun S _ _ z hz => by
      obtain ⟨φ, rfl⟩ := (hker S z).1 hz
      rw [MonObj.comp_pow, Category.comp_id]
      exact hk S φ
  refine ⟨n, g, hn, hg, e, GlobalTheory.T.epi_of_finite_flat R A B B l hfl hs inferInstance _ _ ?_⟩
  rw [← Category.assoc, e, MonObj.comp_pow, MonObj.pow_comp, Category.id_comp, Category.comp_id]
end PositivityTheory.PrwZar
