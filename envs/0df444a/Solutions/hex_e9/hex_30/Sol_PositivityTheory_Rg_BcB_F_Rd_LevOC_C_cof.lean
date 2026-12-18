-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rd.LevOC.C_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:38:05.322339+00:00
-- url     : https://prove2.me/submissions/5e13125e-1e2d-4fea-9333-697419eb5022

import Definitions.hex_f2.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_FrameBound
import Definitions.hex_19.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MconvZeroRight
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_47.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_IwahoriPairLeMaximal
import Theorems.hex_68.hex_68.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_position_cof
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_b3.hex_1d.Thm_PositivityTheory_Rg_BcB_F_Rd_levCof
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcB.F.Tail (I2)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.LevOC
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rd.LevOC
theorem _root_.solution (d : LocData E n) (a : ℕ) {S : Set (Pl E)} :
    ∀ᶠ i : Slot S in cofinite, C d a i = (K2 a (n - a) i.pl : Set (GLw a i.pl × GLw (n - a) i.pl)) := by
  filter_upwards [position_cof (S := S) (Rd.levCof d a)] with i hi
  rcases i with w | w
  · show ((d.lev a w.1 : Subgroup _) : Set (GLw a w.1 × GLw (n - a) w.1)) = (K2 a (n - a) w.1 : Set _)
    have h' : d.lev a w.1 = K2 a (n - a) w.1 := hi.1
    rw [h']
  · show ((d.lev₂ a w.1 : Subgroup _) : Set (GLw a w.1 × GLw (n - a) w.1)) = (K2 a (n - a) w.1 : Set _)
    have h' : d.lev₂ a w.1 = K2 a (n - a) w.1 := hi.2
    rw [h']
end PositivityTheory.Rg.BcB.F.Rd.LevOC
