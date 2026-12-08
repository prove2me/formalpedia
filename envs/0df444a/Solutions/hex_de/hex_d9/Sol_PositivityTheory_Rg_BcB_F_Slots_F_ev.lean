-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Slots.F_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:04:03.847905+00:00
-- url     : https://prove2.me/submissions/d14793af-b638-4934-b6d3-4ba9b8714126

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PPositions
import Theorems.hex_3b.hex_09.Thm_PositivityTheory_Rg_BcB_F_Slots_eventually_loc_mem
import Theorems.hex_85.hex_99.Thm_PositivityTheory_Rg_BcB_F_Slots_ev_sum
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Slots
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Slots
theorem _root_.solution {n : ℕ} {S : Set (Pl E)} (g : GL (Fin n) (Af E)) :
    ∀ᶠ i : Slot S in cofinite, cpn n i g ∈ GlobalTheory.LFun.KGL i.pl n :=
  ev_sum (Subtype.val_injective.tendsto_cofinite.eventually (eventually_loc_mem g))
    (Subtype.val_injective.tendsto_cofinite.eventually (eventually_loc_mem (thF E n g)))
end PositivityTheory.Rg.BcB.F.Slots
