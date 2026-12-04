-- Prove2me | solution 1 for Formalism.L2.SG.Pf.formula_transport_of_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:28.781027+00:00
-- url     : https://prove2.me/submissions/1ebe5b92-0b30-43c5-9e20-91a30d660816

import Mathlib
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Theorems.hex_de.hex_53.Thm_Formalism_L2_SG_Pf_normRep_atPt
import Theorems.hex_52.hex_cc.Thm_Formalism_L2_SG_Pf_formula_transport_term
import Theorems.hex_9b.hex_d0.Thm_Formalism_L2_SG_PairVal_ptOf_spec
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open FormTranspose
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hP : Formalism.L2.SG.RealObj.NuQPin X u u' νq) (hV : Formalism.L2.SG.VolPin.VolumeOddGeneric)
    (hg3 : ∀ i, 3 ≤ D.host.g i) (hPH : Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u')) (hRC : RelCharC)
    (hLD : RowForm.LiftDecompC X Y u u' κ) (hAt : RowForm.LiftAtSomeC X Y u u' κ)
    (hNR : Formalism.L2.SG.PairVal.NormRepExists D u u' (X.Fu u) (Y.what₂ u))
    (hCPU : Formalism.L2.SG.PairVal.CellPtUnique D u u' (X.Fu u) (Y.what₂ u)) :
    RowForm.FormTranspC X Y u u' (Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) νq κ := by
  intro R ρ s hrel g hg g' hg' hdec
  have hat : s.1.toTerm.atPt (Formalism.L2.SG.PairVal.ptOf s.1.toTerm) := by
    obtain ⟨w0, hw0⟩ := hAt R ρ s hrel
    exact Formalism.L2.SG.PairVal.ptOf_spec _ ⟨w0, hw0, hrel⟩
  have hG : s.1.G ≠ 0 := by
    have h1 := s.2.1
    intro h0
    apply h1
    show Gt s.1 = 0
    unfold Gt; rw [if_pos h0]
  exact formula_transport_term X Y u u' νq hP hV hg3 hPH hRC hNR hCPU
    (fun t w' F' L U hN hG => normRep_atPt X Y u u' t w' F' L U hN hG) s.1 hrel s.2.2.1 hG hat (hLD R ρ s hrel).1
    g hg g' hg' hdec
end Formalism.L2.SG.Pf
