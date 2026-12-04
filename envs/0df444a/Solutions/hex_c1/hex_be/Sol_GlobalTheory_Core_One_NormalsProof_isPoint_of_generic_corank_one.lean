-- Prove2me | solution 1 for GlobalTheory.Core.One.NormalsProof.isPoint_of_generic_corank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:09.307868+00:00
-- url     : https://prove2.me/submissions/00e24239-9c41-463f-8be3-bd00a1764bc1

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_07.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNml
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfGenericCorankOne
import Theorems.hex_33.hex_f5.Thm_Formalism_L2_SG_Pf_MainEqNml_occ_iffG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna
  Formalism.L2.SG.Pf.MainEqLoc Formalism.L2.SG.Pf.MainEqFam GlobalTheory.SnFam GlobalTheory.Core.One
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.One GlobalTheory.Core.One.NormalsProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.NGCut.NormalVectorPairings Formalism.L2.SG.Pf.MainEqNml
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
variable {Y u}
namespace GlobalTheory.Core.One.NormalsProof
theorem _root_.solution {νL νB : X.B.I.Ginf → Measure X.B.I.Ginf} {ng : PN.Pts D.host.E D.R.rS → ℝ}
    {c : Set (TauC Y u u)} {γ : PN.Pts D.host.E D.R.rS} {t : TauC Y u u} (h : IsGenericCorankOneTerm Y u c γ t) :
    PN.IsPt (genT (Y.tO u u)) (NOfG Y u νL νB ng) γ :=
  ⟨clsG Y u t, nmlOf Y u u t, (occ_iffG Y u νL νB ng _ γ _).2 ⟨t, ⟨h.1, h.2.1, rfl, h.2.2.2⟩, rfl⟩⟩
end GlobalTheory.Core.One.NormalsProof
