-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.liftN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:48:05.722171+00:00
-- url     : https://prove2.me/submissions/9c6a5cf0-5af7-450c-adb3-06392fa54bb8

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Theorems.hex_3b.hex_19.Thm_Formalism_L2_SG_Pf_RegroupPf_ratLink_fst_inj
import Theorems.hex_44.hex_70.Thm_Formalism_L2_SG_Pf_RegroupPf_liftN_spec
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
variable (Y : Full X) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (ρ : (Y.cs u).Cl) {x : X.B.I.GA} {m : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x m)
    (hm : m ∈ NLam ((Y.cs u).lamOf ρ) (lf D (X.Fu u))) : liftN Y u ρ x.1 = x := by
  have h : x.1 ∈ NOcol (X.Fu u) (Y.cs u) ρ := ⟨x, m, hx, rfl, hm⟩
  obtain ⟨n, hn, he, _⟩ := liftN_spec Y u ρ h
  exact ratLink_fst_inj hn hx he.symm
end Formalism.L2.SG.Pf.RegroupPf
