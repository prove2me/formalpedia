-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.hermP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:16.911871+00:00
-- url     : https://prove2.me/submissions/44885429-a8bf-4315-a63f-8f28d4783cca

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_04.hex_b9.Thm_GlobalTheory_HilbertLevels_herm_lev
import Theorems.hex_53.hex_38.Thm_GlobalTheory_HilbertLevels_nP_pos
import Theorems.hex_00.hex_e7.Thm_GlobalTheory_HilbertLevels_cc_eq
import Theorems.hex_e6.hex_8d.Thm_GlobalTheory_HilbertLevels_measY
import Theorems.hex_1c.hex_1a.Thm_Formalism_IndefR_PeterssonHilbertSpace_isHermPos_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HilbertLevels
open Formalism.IndefR.Lev Formalism.IndefR.RecTie Formalism.IndefR.PeterssonHilbertSpace
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
namespace GlobalTheory.HilbertLevels
theorem _root_.solution (hI : Inputs D) (hB : R.BaseW F) (b : Bool) (μ : D.what₂.Tup) {j : ℕ} (hj : j ≤ D.R.m - 1) :
    IsHermPos ((toChainReal R F tupT hm hTop).CC b μ j) ((toChainReal R F tupT hm hTop).ipP b μ j) := by
  have h0 := measY R hB.models (tupT μ) hj hm
  rw [cc_eq R F tupT hm hTop b μ (by omega)]
  exact isHermPos_scale (herm_lev hI hB.models.inf (D.sp.Y_sig _) (R.MY j) (R.βY j) (R.datYt (tupT μ) j R.triv) h0.1 h0.2)
    (inv_pos.2 (nP_pos F b))
end GlobalTheory.HilbertLevels
