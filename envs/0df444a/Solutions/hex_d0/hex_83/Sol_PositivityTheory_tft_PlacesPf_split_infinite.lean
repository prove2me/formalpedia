-- Prove2me | solution 1 for PositivityTheory.tft.PlacesPf.split_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:47:51.938621+00:00
-- url     : https://prove2.me/submissions/51af863d-27de-4f78-b62f-54f6bd906d96

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_5b.hex_c2.Thm_Formalism_L2_SG_Pf_GoodS_finrank_pos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_ff.hex_36.Thm_GroundTheory_Global_hasDirichletDensity_setOf_splitsCompletely
import Theorems.hex_a0.hex_44.Thm_GroundTheory_Global_hasDirichletDensity_zero_of_finite
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Module GroundTheory.Global GroundTheory.Global.SemiLocal Topology
open PositivityTheory PositivityTheory.tft PositivityTheory.tft.PlacesPf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.tft.PlacesPf
theorem _root_.solution [IsGalois F E] :
    {v : HeightOneSpectrum (𝓞 F) | SplitsCompletely E v}.Infinite := by
  intro hfin
  have h1 := hasDirichletDensity_setOf_splitsCompletely F E
  have h0 := hasDirichletDensity_zero_of_finite hfin
  unfold NumberField.Set.HasDirichletDensity at h1 h0
  have h := tendsto_nhds_unique h1 h0
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  rw [one_div] at h
  exact (inv_ne_zero hpos.ne') h
end PositivityTheory.tft.PlacesPf
