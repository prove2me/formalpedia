-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.levS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:26.233149+00:00
-- url     : https://prove2.me/submissions/7a2e8bd8-fc1f-4f53-aaa0-f0c09adac565

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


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
open Formalism.IndefR.Lev
open scoped ComplexOrder
variable {D : D7}
namespace GlobalTheory.HilbertLevels
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L L' : LevDat D.host.E ℂ V.rank}
    (h : ∀ x ∈ lev D.sp.cm V.gram β L', x ∈ lev D.sp.cm V.gram β L ∧ levFn β L' x = levFn β L x) :
    ∀ k ∈ levS V β L', k ∈ levS V β L ∧ levChi V β L k = levChi V β L' k := by
  intro k hk
  obtain ⟨h1, h2⟩ := h _ hk.2
  exact ⟨⟨hk.1, h1⟩, (congrArg (fun u : ℂˣ => (u : ℂ)) h2).symm⟩
end GlobalTheory.HilbertLevels
