-- Prove2me | solution 1 for PIW.MassDataColumns.vT_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:47.191248+00:00
-- url     : https://prove2.me/submissions/a2122563-4e4c-48a2-b2ea-c39b27fbaf87

import Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
import Definitions.hex_a5.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
import Theorems.hex_97.hex_e5.Thm_MassDataIdxSteps_adq_e_cong
import Theorems.hex_05.hex_42.Thm_MassDataIdxSteps_adq_f_cong
import Theorems.hex_0b.hex_93.Thm_MassDataIdxSteps_adq_z_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (t : IdxD D) : vT X hb u p t - adqRef X hb u p t ∈ gLam X p := by
  rcases t with a | ((i | v) | c)
  · exact adq_e_cong X hb u p a
  · show adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i) -
      adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i) ∈ gLam X p
    rw [sub_self]
    exact zero_mem _
  · exact adq_z_cong X hb u p
  · exact adq_f_cong X hb u p (Fin.rev c)
end PIW.MassDataColumns
