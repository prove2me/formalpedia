-- Prove2me | solution 1 for GlobalTheory.RallisCuspStab.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:09:31.210932+00:00
-- url     : https://prove2.me/submissions/e3462644-7af3-4113-a9bb-90e66b7b39b3

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_99.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActEquivSymmApply
import Definitions.hex_0d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalUnitaryLagrangianActionEqOfMemFrameUnipo
import Theorems.hex_17.hex_66.Thm_GlobalTheory_RallisCuspStab_exists_leftInv
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RallisCuspStab
open GlobalTheory.MixModel GlobalTheory.RallisCusp
variable {D : D7}
namespace GlobalTheory.RallisCuspStab
theorem _root_.solution {m s : ℕ} (I : Matrix (Fin m) (Fin s) D.host.E) (hI : LinearIndependent D.host.E I.transpose)
    (v : Fin m → D.host.E) (a : Fin s → AE D) (h : (fun i => incA D (v i)) = I.map (incA D) *ᵥ a) :
    ∃ b : Fin s → D.host.E, v = I *ᵥ b := by
  obtain ⟨L, hL⟩ := exists_leftInv I hI
  refine ⟨L *ᵥ v, ?_⟩
  have ha : a = fun j => incA D ((L *ᵥ v) j) := by
    have h1 : L.map (incA D) *ᵥ (fun i => incA D (v i)) = a := by
      rw [h, Matrix.mulVec_mulVec, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    rw [← h1]
    funext j
    exact (RingHom.map_mulVec (incA D) L v j).symm
  funext i
  apply incA_injective
  have := congrFun h i
  rw [this, ha]
  exact (RingHom.map_mulVec (incA D) I (L *ᵥ v) i).symm
end GlobalTheory.RallisCuspStab
