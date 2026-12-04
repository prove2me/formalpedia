-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActR.kB_inv_fix_nxt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:44:15.664481+00:00
-- url     : https://prove2.me/submissions/76bea1b6-3f8b-4be2-a82a-262a7f8dc83b

import Mathlib
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_ed.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLChi
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Theorems.hex_0e.hex_64.Thm_Formalism_L2_SG_NormCut_column_fixed_holds
import Theorems.hex_33.hex_e1.Thm_Formalism_L2_SG_NormCut_mem_Kset_inv
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open Matrix
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.SatGramRep
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.SatGramActR
theorem _root_.solution {w : D.what₂.Word} (h : Hfin X w) (γ : Gam X w)
    (hk : ((h : X.B.I.Gf) * X.xu w)⁻¹ * (iotaF X w γ : X.B.I.Gf) * ((h : X.B.I.Gf) * X.xu w) ∈ X.B.I.Kset) :
    ∀ a, CongG X (X.B.I.fmat (((h : X.B.I.Gf) * X.xu w)⁻¹ * (iotaF X w γ : X.B.I.Gf) *
      ((h : X.B.I.Gf) * X.xu w))⁻¹ *ᵥ nxt X.e0 X.z0 a) (nxt X.e0 X.z0 a) := by
  have e : (((iotaF X w γ * h : Hfin X w) : X.B.I.Gf) * X.xu w)⁻¹ * ((h : X.B.I.Gf) * X.xu w) =
      (((h : X.B.I.Gf) * X.xu w)⁻¹ * (iotaF X w γ : X.B.I.Gf) * ((h : X.B.I.Gf) * X.xu w))⁻¹ := by
    push_cast
    group
  have hK : (((iotaF X w γ * h : Hfin X w) : X.B.I.Gf) * X.xu w)⁻¹ * ((h : X.B.I.Gf) * X.xu w) ∈ X.B.I.Kset := by
    rw [e]; exact mem_Kset_inv X hk
  have h2 := (column_fixed_holds X w (iotaF X w γ * h) h hK).2
  rw [e] at h2
  exact h2
end Formalism.L2.SG.Pf.SatGramActR
