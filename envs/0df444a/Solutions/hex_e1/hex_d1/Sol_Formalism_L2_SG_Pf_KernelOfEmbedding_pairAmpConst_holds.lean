-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KernelOfEmbedding.pairAmpConst_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:58.227488+00:00
-- url     : https://prove2.me/submissions/8086b630-87a4-4ad1-8cb0-7d61133bf581

import Mathlib
import Definitions.hex_2c.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsOf
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
import Definitions.hex_9b.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsRf
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Closed_NeatKu_holds
import Theorems.hex_76.hex_3a.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_pairAmpConst_of
import Theorems.hex_67.hex_02.Thm_Formalism_L2_SG_Pf_ampRepNC_holds
import Theorems.hex_75.hex_2b.Thm_Formalism_L2_SG_Pf_iotaRepC_holds
import Theorems.hex_62.hex_26.Thm_chi_n_bilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X}
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
theorem _root_.solution (hRF : Formalism.L2.SG.Pf.FibreCounting.RowFree Y)
    (hOI : ∀ w w', OOIntAll X w w' (X.Fu w) (X.Fu w') (Y.what₂ w) (Y.what₂ w')) : PairAmpConst Y :=
  pairAmpConst_of (fun w => Formalism.L2.SG.Closed.NeatKu_holds X w Y.hK) hRF Formalism.L2.SG.Pf.iotaRepC_holds
    Formalism.L2.SG.Pf.ampRepNC_holds (fun _ X => chi_n_bilinear X) hOI
end Formalism.L2.SG.Pf.KernelOfEmbedding
