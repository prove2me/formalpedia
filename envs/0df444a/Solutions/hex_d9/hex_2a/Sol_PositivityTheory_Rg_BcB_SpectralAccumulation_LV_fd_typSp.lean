-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.fd_typSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:21:32.288564+00:00
-- url     : https://prove2.me/submissions/c6719190-dd85-4fc5-a097-2480823c6edc

import Definitions.hex_a0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TypeBOfMemTypSp
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypes
import Definitions.hex_f4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_FiniteDimensionalTypeSpaceOfDisc
import Theorems.hex_e0.hex_0a.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finiteDimensional_type_space_of_disc
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_7f.hex_c1.Thm_GroundTheory_PAdicHodge_finiteDimensional_of_le
import Theorems.hex_22.hex_b6.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_Kf_top
import Theorems.hex_9c.hex_77.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_lt_le_Wf
import Theorems.hex_d9.hex_59.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_typeB_lt
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LV
theorem _root_.solution (hA : AdmDisc) {N : ℕ} (t : Tr E N) (ht : t.Disc) (K : Subgroup (GL (Fin N) (Af E)))
    (hK : IsOpen (K : Set (GL (Fin N) (Af E)))) (W : Submodule ℂ (Kinf E N → ℂ)) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (TypSp K W t.space) := by
  have := finiteDimensional_type_space_of_disc hA K hK W t le_rfl ht
  refine Submodule.finiteDimensional_of_le (S₂ := TypSp (Kf N K N) (Wf N W N) t.space) (Submodule.span_le.2 ?_)
  rintro φ ⟨hφ, hT⟩
  exact Submodule.subset_span ⟨hφ, fun u hu g => hT.1 u (Kf_top hu) g, fun g => lt_le_Wf (typeB_lt hT g)⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
