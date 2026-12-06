-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kunf.isCompact_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:27.255349+00:00
-- url     : https://prove2.me/submissions/1d197e16-c2c0-4043-b068-4dc686c71fcb

import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock
import Definitions.hex_7b.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_TBlkEqTFMulProdTV
import Definitions.hex_f9.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IsClosedSiegelStabiliser
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_32.hex_18.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__a01a5ec3a4fa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.kunf
theorem _root_.solution (d : SD σ) : IsCompact (d.K : Set d.G) :=
  SecA.isCompact_stdK' d.B d.Y d.ok.good d.b d.K d.ok.stdK
end PositivityTheory.SiegelWeilFormula.kunf
