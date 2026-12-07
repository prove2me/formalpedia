-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.R3.betaPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:52.220233+00:00
-- url     : https://prove2.me/submissions/acb4afc2-c855-48f9-afce-038f6e8563bb

import Definitions.hex_05.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdjKer0
import Definitions.hex_24.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ActHecke
import Definitions.hex_71.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_CharacterIntegrability_BetaPow
import Theorems.hex_7c.hex_65.Thm_PositivityTheory_Rg_BcB_F_R3_convF_zero
import Theorems.hex_96.hex_93.Thm_PositivityTheory_Rg_BcB_F_R3_convF_pw
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.R3
attribute [local instance] borelG borelF borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.R3
theorem _root_.solution (hCM : Tail.ConvMul) {B : Block E} (t : PT B) (k : ℕ) {A : Type} (U : Subgroup (Hf E B.a B.b))
    (F : A × B.κ → H E B.a B.b → ℂ) (hU : IsOpen (U : Set (Hf E B.a B.b)))
    (hF : ∀ i, ∀ u ∈ U, ∀ x, F i (x * finH u) = F i x)
    (hfin : ∀ j ≤ k, IsFinM (t.pw j).ψ) (hfinA : IsFinM (t.adj'.pw k).ψ)
    (c : ℂ) (hc : c ≠ 0) (hF0 : F ≠ 0) (heig : convF B.ν (t.sq k).ψ F = c • F) :
    (convF B.ν t.ψ)^[k + 1] F ≠ 0 := by
  intro h0
  have h1 : convF B.ν (t.sq k).ψ F = convF B.ν (t.adj'.pw k).ψ (convF B.ν (t.pw k).ψ F) :=
    (hCM E B A (t.adj'.pw k).ψ (t.pw k).ψ U F hfinA (hfin k le_rfl) hU hF).1
  rw [convF_pw hCM t U F hU hF k hfin, h0, convF_zero] at h1
  rw [h1] at heig
  rcases smul_eq_zero.mp heig.symm with h | h
  · exact hc h
  · exact hF0 h
end PositivityTheory.Rg.BcB.F.R3
