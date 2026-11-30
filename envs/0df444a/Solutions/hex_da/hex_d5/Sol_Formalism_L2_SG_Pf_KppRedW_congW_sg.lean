-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.congW_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:49:10.987453+00:00
-- url     : https://prove2.me/submissions/bba7ca7b-8a68-43c0-896f-da904ce3a8a0

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_b7.hex_44.Thm_Formalism_L2_SG_Pf_KppRedW_sg_intCast
import Theorems.hex_53.hex_79.Thm_Formalism_L2_SG_Pf_KppRedW_sg_Wq
import Theorems.hex_33.hex_e4.Thm_Formalism_L2_SG_Pf_KppRedW_sg_Wq_iff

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
theorem _root_.solution {t : I.E ⊗[I.F] Af I.F} {m : ZMod p} :
    CongW (w := wc I w) p (sg I t) m ↔ CongW (w := w) p t m := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [← sg_Wq_iff, map_sub, sg_intCast]
    exact h
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have := sg_Wq h
    rwa [map_sub, sg_intCast] at this
end Formalism.L2.SG.Pf.KppRedW
