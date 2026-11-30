-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.congW_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:37:51.819611+00:00
-- url     : https://prove2.me/submissions/153e9de6-90a8-4276-b2a4-29110b281010

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_fc.hex_6c.Thm_Formalism_L2_SG_Pf_KppRedW_Wq_mul
import Theorems.hex_07.hex_0e.Thm_P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
import Theorems.hex_8c.hex_0c.Thm_Formalism_L2_SG_Pf_KppRedW_intCast_int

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
theorem _root_.solution {t t' : I.E ⊗[I.F] Af I.F} {m m' : ZMod p} (ht' : t' ∈ IntAf I.F I.E)
    (h : CongW (w := w) p t m) (h' : CongW (w := w) p t' m') : CongW (w := w) p (t * t') (m * m') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  refine ⟨c * c', by push_cast; ring, ?_⟩
  have e : t * t' - ((c * c' : ℤ) : I.E ⊗[I.F] Af I.F) =
      (t - (c : I.E ⊗[I.F] Af I.F)) * t' + (c : I.E ⊗[I.F] Af I.F) * (t' - (c' : I.E ⊗[I.F] Af I.F)) := by
    push_cast; ring
  rw [e]
  exact add_mem (Wq_mul' hc ht') (Wq_mul hc' (intCast_int c))
end Formalism.L2.SG.Pf.KppRedW
