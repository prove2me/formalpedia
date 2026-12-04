-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppFrameW.gram_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:41.898488+00:00
-- url     : https://prove2.me/submissions/80778f5f-5a2a-4f61-903c-7e64f194e360

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Theorems.hex_82.hex_4c.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_sub_right
import Theorems.hex_a7.hex_21.Thm_Formalism_L2_SG_Pf_KppRedW_hhat_Lq_right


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}
namespace Formalism.L2.SG.Pf.KppFrameW
theorem _root_.solution {r : ℕ} {fr frd : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F} (hfrd : ∀ i, frd i ∈ I.Lf)
    (hg : GramW w fr frd) {c : Fin r → Fin I.n → I.E} (hc : ∀ j, fr j - iv I (c j) ∈ Lq I w) :
    GramW w (fun j => iv I (c j)) frd := fun i j => by
  have := sub_mem (hg i j) (hhat_Lq_right (hfrd i) (hc j))
  convert this using 1
  rw [hhat_sub_right]
  ring
end Formalism.L2.SG.Pf.KppFrameW
