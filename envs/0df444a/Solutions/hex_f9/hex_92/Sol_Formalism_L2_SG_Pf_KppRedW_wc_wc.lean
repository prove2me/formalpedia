-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.wc_wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:03.499173+00:00
-- url     : https://prove2.me/submissions/cbb704cf-8fc0-4338-957d-b322a17717ea

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_93.hex_a8.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_mem_wc
import Theorems.hex_a4.hex_06.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_sigO_sigO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
variable (w : HeightOneSpectrum (𝓞 I.E))
variable {I w}
namespace Formalism.L2.SG.Pf.KppRedW
theorem _root_.solution (w : HeightOneSpectrum (𝓞 I.E)) : wc I (wc I w) = w := by
  refine HeightOneSpectrum.ext ?_
  ext a
  rw [mem_wc, mem_wc, sigO_sigO]
end Formalism.L2.SG.Pf.KppRedW
