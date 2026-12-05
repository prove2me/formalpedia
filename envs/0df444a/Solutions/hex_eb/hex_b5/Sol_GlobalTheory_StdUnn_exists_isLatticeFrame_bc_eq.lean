-- Prove2me | solution 1 for GlobalTheory.StdUnn.exists_isLatticeFrame_bc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:21.518976+00:00
-- url     : https://prove2.me/submissions/2acacc8f-8559-4cb2-be0d-2c457cf091f5

import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_8e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealPlacesIdempotentExtensionAdelesStatement
import Definitions.hex_09.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsLatticeFrameBcEq
import Theorems.hex_a8.hex_6f.Thm_GlobalTheory_StdUnn_bc_idemGlue_of_one
import Theorems.hex_20.hex_f6.Thm_GlobalTheory_StdUnn_isLatticeFrame_idemGlue
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_cd.hex_91.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame_isMajorantFrame
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_47.hex_86.Thm_GlobalTheory_T_exists_realPlacesIdempotent_extensionAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn
namespace GlobalTheory.StdUnn
theorem _root_.solution (D : D7) (A : HSp D) (a : GL (Fin A.rank) (AE D)) :
    ∃ b : GL (Fin A.rank) (AE D), IsLatticeFrame (frameLat A) b ∧
      ∀ w, Formalism.UG.bc (compInf D.host.F D.host.E w) b = Formalism.UG.bc (compInf D.host.F D.host.E w) a := by
  obtain ⟨b₀, hb₀, -⟩ :=
    Frames.exists_isLatticeFrame_isMajorantFrame (isCMExt_host D) (isHermND_gram A) (frameLat A)
  obtain ⟨e, hee, -, hfin, hinf, -, -⟩ := GlobalTheory.T.exists_realPlacesIdempotent_extensionAdeles D
  exact ⟨idemGlue e hee b₀ a, isLatticeFrame_idemGlue hee hb₀ a hfin, fun w => bc_idemGlue_of_one hee b₀ a _ (hinf w)⟩
end GlobalTheory.StdUnn
