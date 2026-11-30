-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.congW_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:14.545768+00:00
-- url     : https://prove2.me/submissions/c9c60697-b69a-4c2c-a38e-960dd89dbc88

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_01.hex_58.Thm_Formalism_L2_SG_Pf_KppRedW_congW_add
import Theorems.hex_8b.hex_c2.Thm_Formalism_L2_SG_Pf_KppRedW_congW_neg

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
variable {p : ℕ}
namespace Formalism.L2.SG.Pf.KppRedW
theorem _root_.solution {t t' : I.E ⊗[I.F] Af I.F} {m m' : ZMod p} (h : CongW (w := w) p t m)
    (h' : CongW (w := w) p t' m') : CongW (w := w) p (t - t') (m - m') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact congW_add h (congW_neg h')
end Formalism.L2.SG.Pf.KppRedW
