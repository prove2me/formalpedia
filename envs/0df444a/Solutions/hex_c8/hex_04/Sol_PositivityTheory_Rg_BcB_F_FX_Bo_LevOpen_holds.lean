-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.Bo.LevOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:40:30.152136+00:00
-- url     : https://prove2.me/submissions/9b651085-d71a-4131-b328-ca9ba4bdaf7b

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_47.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_IwahoriPairLeMaximal
import Definitions.hex_f7.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PPositions
import Definitions.hex_e6.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_LevOpen
import Theorems.hex_ca.hex_e6.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_LevelOpenness_g__open_1f3d15a9bb04
import Theorems.hex_fa.hex_95.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_LevelOpenness_g__open_c9efe3d53046
import Theorems.hex_70.hex_74.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_LevelOpenness_loc_LOk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ec.hex_60.Thm_PositivityTheory_Rg_BcB_F_slots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcB.G8
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F
namespace PositivityTheory.Rg.BcB.F.FX.Bo
theorem _root_.solution : LevOpen := by
  intro hR E _ _ _ n π S F₀ T' c e b a ha
  have hd := LevelOpenness.loc_LOk F₀ T' c e b
  exact ⟨LevelOpenness.g₁_open slots F₀.hSec _ hd a ha, LevelOpenness.g₂_open slots F₀.hSec _ hd a ha⟩
end PositivityTheory.Rg.BcB.F.FX.Bo
