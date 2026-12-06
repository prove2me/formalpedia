-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFP.OswGen.indicator_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:13.219523+00:00
-- url     : https://prove2.me/submissions/21d029ec-aa7f-43d1-999c-e1b96bcbc721

import Definitions.hex_e8.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_MulCoordMem
import Definitions.hex_af.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_HgSch
import Definitions.hex_17.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_FockOf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP PositivityTheory.SiegelWeilFormula.KFP.OswGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
namespace PositivityTheory.SiegelWeilFormula.KFP.OswGen
theorem _root_.solution {X : Type} [TopologicalSpace X] {N : Set X} (ho : IsOpen N) (hc : IsClosed N)
    (hk : IsCompact N) : N.indicator (fun _ => (1 : ℂ)) ∈ SB X := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro' hk hc fun x hx => ?_⟩
  · by_cases hx : x ∈ N
    · filter_upwards [ho.mem_nhds hx] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  · exact Set.indicator_of_notMem hx _
end PositivityTheory.SiegelWeilFormula.KFP.OswGen
