-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.Slice.measurePreserving_eqB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:07:00.241325+00:00
-- url     : https://prove2.me/submissions/150e65c0-19aa-412b-b593-81b119ed97a0

import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
import Definitions.hex_15.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSliceB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ed.hex_8a.Thm_GlobalTheory_CompanionTheory_WaveK_Word_Pr_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory.RgBcC.Bridge (along atW)
open scoped Classical InnerProductSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.Slice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
variable [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] {μa : Measure (G a)} [μa.IsHaarMeasure]
  {μb : Measure (G b)} [μb.IsHaarMeasure] {ν : Measure (Hf E a b)} [ν.IsHaarMeasure]
namespace PositivityTheory.Rg.BcB.CG.Slice
theorem _root_.solution (μa : Measure (G a)) [SigmaFinite μa] (μb : Measure (G b)) [SigmaFinite μb]
    (ν : Measure (Hf E a b)) [SigmaFinite ν] (v : InfinitePlace E) :
    MeasurePreserving (eqB (a := a) v) ((Measure.pi fun _ => μa).prod ((Measure.pi fun _ => μb).prod ν))
      (μb.prod (restB μa μb ν v)) := by
  have h1 := (measurePreserving_piEquivPiSubtypeProd (fun _ : InfinitePlace E => μb) (fun w => w = v)).prod
    (MeasurePreserving.id ν)
  have h2 := measurePreserving_prodAssoc (Measure.pi fun _ : {w : InfinitePlace E // w = v} => μb)
    (Measure.pi fun _ : {w : InfinitePlace E // ¬ w = v} => μb) ν
  have h3 := (measurePreserving_funUnique μb {w : InfinitePlace E // w = v}).prod
    (MeasurePreserving.id ((Measure.pi fun _ : {w : InfinitePlace E // ¬ w = v} => μb).prod ν))
  have he1 := h3.comp (h2.comp (by convert h1 <;> rfl))
  have h4 := (MeasurePreserving.id (Measure.pi fun _ : InfinitePlace E => μa)).prod he1
  have h5 := (measurePreserving_prodAssoc (Measure.pi fun _ : InfinitePlace E => μa) μb
    ((Measure.pi fun _ : {w : InfinitePlace E // ¬ w = v} => μb).prod ν)).symm _
  have h6 := (Measure.measurePreserving_swap (μ := Measure.pi fun _ : InfinitePlace E => μa) (ν := μb)).prod
    (MeasurePreserving.id ((Measure.pi fun _ : {w : InfinitePlace E // ¬ w = v} => μb).prod ν))
  have h7 := measurePreserving_prodAssoc μb (Measure.pi fun _ : InfinitePlace E => μa)
    ((Measure.pi fun _ : {w : InfinitePlace E // ¬ w = v} => μb).prod ν)
  exact h7.comp (h6.comp (h5.comp h4))
end PositivityTheory.Rg.BcB.CG.Slice
