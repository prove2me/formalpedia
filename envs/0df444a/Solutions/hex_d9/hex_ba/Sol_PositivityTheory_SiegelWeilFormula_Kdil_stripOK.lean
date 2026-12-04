-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.stripOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:21.979382+00:00
-- url     : https://prove2.me/submissions/cbb84211-2804-4774-8acd-90d5ed654ca8

import Definitions.hex_d1.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
import Definitions.hex_ff.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnIteratedDerivFamily
import Definitions.hex_22.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripOpenRealDiscs
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableOfNumberField
import Definitions.hex_d8.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AesmIteratedDerivReal
import Definitions.hex_e3.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerMulJG
import Definitions.hex_14.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Bridge
import Theorems.hex_29.hex_5f.Thm_GlobalTheory_CompanionTheory_Strip_strip_open_real_discs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution : StripOK := GlobalTheory.CompanionTheory.Strip.strip_open_real_discs
end PositivityTheory.SiegelWeilFormula.Kdil
