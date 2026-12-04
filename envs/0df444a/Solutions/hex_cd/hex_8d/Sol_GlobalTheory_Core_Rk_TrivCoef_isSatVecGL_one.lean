-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TrivCoef.isSatVecGL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:05:22.913475+00:00
-- url     : https://prove2.me/submissions/8be435ce-4da4-462d-af81-e3af2f2a8490

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Theorems.hex_9d.hex_0a.Thm_GlobalTheory_Core_Rk_TrivCoef_chiDelta_trivParGL
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_7c.hex_0b.Thm_GlobalTheory_LFun_isSatVecGL_of_isSpherical
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrivCoef
open GlobalTheory.LFun GlobalTheory.PRep
open Formalism.MainNotions.SchurIrreducible (IsSplit)
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)
namespace GlobalTheory.Core.Rk.TrivCoef
theorem _root_.solution :
    IsSatVecGL w (1 : Representation ℂ (GL (Fin n) (w.adicCompletion E)) ℂ) 1
      (Finset.univ.val.map (trivParGL w n)) := by
  have hs : Formalism.UG.IsSpherical E w (fun i => (trivParGL w n i : ℂ))
      (fun _ : GL (Fin n) (w.adicCompletion E) => (1 : ℂ)) := fun b g k _ _ => by
    rw [chiDelta_trivParGL, one_mul]
  have h := isSatVecGL_of_isSpherical hs (fun h0 => one_ne_zero (congrFun h0 1))
  exact IsSatVecGL.of_map (LinearMap.pi fun _ => LinearMap.id) (fun g y => rfl)
    (fun a b hab => congrFun hab 1) h
end GlobalTheory.Core.Rk.TrivCoef
