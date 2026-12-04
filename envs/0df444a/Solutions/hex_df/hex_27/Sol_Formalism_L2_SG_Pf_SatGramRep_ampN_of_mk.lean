-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramRep.ampN_of_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:24:43.743992+00:00
-- url     : https://prove2.me/submissions/53ad5749-f245-4558-a4c5-8f6cb08c5cd6

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Theorems.hex_15.hex_c7.Thm_Formalism_L2_SG_Pf_SatGramRep_grel_rep
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramRep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
variable {F0 F0' TR cs cs'}
namespace Formalism.L2.SG.Pf.SatGramRep
theorem _root_.solution (FdN FdN' : Set X.B.I.Ginf) (hA : AmpRepN F0 F0' cs cs')
    (hF : FundExists X u u' F0 F0' what₂ rows') (hO : OOIntAll X u u' F0 F0' what₂ rows')
    (t : GTerm X u u' F0 F0' what₂ rows') (p : GCar X u u' F0 F0' t.lam t.lam') (hp : t.cls = Quot.mk _ p)
    (Ω : Set X.B.I.Ginf) (hΩ : Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' t.lam t.lam' p.1.2) Ω) :
    ampN cs cs' FdN FdN' t =
      (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
       ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
        (chiN X (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) p.1.1) •
          OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ω (X.Wu u) (X.Wu u') p.1.1.1)) := by
  have hFt : Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t) (FundOf t) := by
    have h := hF t
    unfold FundOf
    rw [dif_pos h]
    exact h.choose_spec
  have key := hA t.lam t.lam' t.mem t.mem' t.rep p (grel_rep t p hp) (FundOf t) Ω hFt hΩ (hO t)
  have hc := congrArg (fun z => ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) • z) key
  exact hc
end Formalism.L2.SG.Pf.SatGramRep
