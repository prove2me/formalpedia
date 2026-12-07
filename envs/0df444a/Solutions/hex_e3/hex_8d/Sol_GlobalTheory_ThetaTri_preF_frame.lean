-- Prove2me | solution 1 for GlobalTheory.ThetaTri.preF_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:38.953972+00:00
-- url     : https://prove2.me/submissions/2b77aff4-63ba-4d24-91dc-fb2e1fb65f8f

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_c9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacteristicFunctionIntegralApply
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_fd.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RightInv
import Definitions.hex_4b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftEquivariance
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_SplitHeckeAdj_fin_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThetaTri
open scoped TensorProduct
open MeasureTheory Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ThetaLoc Formalism.L2.Theta
namespace GlobalTheory.ThetaTri
theorem _root_.solution {D : D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ} (PV : Formalism.IndefR.principalLevelFrame.RowPsi V n)
    (y : Formalism.AUTREP.GAf D.host.E n) : preF PV ((Formalism.L2.Theta.finHom V).rangeRestrict (PV.ψ y)) = y := by
  classical
  have h : ∃ x, (Formalism.L2.Theta.finHom V).rangeRestrict (PV.ψ x) = (Formalism.L2.Theta.finHom V).rangeRestrict (PV.ψ y) :=
    ⟨y, rfl⟩
  unfold preF
  rw [dif_pos h]
  exact PV.inj (GlobalTheory.SplitHeckeAdj.fin_inj V (PV.into _) (PV.into _) h.choose_spec)
end GlobalTheory.ThetaTri
