-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinTor.emb_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:17:28.536491+00:00
-- url     : https://prove2.me/submissions/1186f47b-2f84-42d1-a5b9-d029a61f745f

import Mathlib
import Definitions.hex_aa.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotTrHolds
import Definitions.hex_f6.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinCut
import Definitions.hex_e7.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HaarMeasureTransportInvariant
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_3c.hex_2c.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_n_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_bb.hex_09.Thm_P2M_Formalism_L2_SG_Pf_WuBL_trG_closedEmb__ef318f931d41


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.LocWSOf Formalism.MainNotions.S
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {v : InfinitePlace X.B.I.F} {lam : ℂ}
  {Q : Matrix (Fin X.B.I.n) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ} {Qi : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin X.B.I.n) ℂ}
variable (hT : IsTranspC X v lam D.R.k D.R.rS Q Qi) (u u' : D.what₂.Word) (γ : Formalism.REAL.UJ (X.B.I.ε v))
  (μRv : Measure (Formalism.REAL.UJ (X.B.I.ε v)))
include hT
namespace Formalism.L2.SG.Pf.Carrier.CarPinTor
theorem _root_.solution : Topology.IsClosedEmbedding
    (fun x : Formalism.REAL.UJ (X.B.I.ε v) => (Matrix.of.symm (trG Q Qi x) : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)) :=
  Formalism.L2.SG.Pf.WuBL.trG_closedEmb' n_eq _ hT.2.1
end Formalism.L2.SG.Pf.Carrier.CarPinTor
