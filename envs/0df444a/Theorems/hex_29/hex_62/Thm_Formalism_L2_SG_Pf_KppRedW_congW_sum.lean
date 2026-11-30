-- Prove2me | Theorems.hex_29.hex_62.Thm_Formalism_L2_SG_Pf_KppRedW_congW_sum
-- name    : Formalism.L2.SG.Pf.KppRedW.congW_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:32:19.173935+00:00
-- url     : https://prove2.me/theorems/29626758-6de1-4999-aecb-c165de3adf36
-- title:
--   Kpp Red W: cong W sum
-- statement:
--   The Kpp Red W construction uses the cong W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L260-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L260-L267

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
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

theorem Formalism.L2.SG.Pf.KppRedW.congW_sum {ι : Type*} (s : Finset ι) {t : ι → I.E ⊗[I.F] Af I.F} {m : ι → ZMod p}
    (h : ∀ i ∈ s, CongW (w := w) p (t i) (m i)) : CongW (w := w) p (∑ i ∈ s, t i) (∑ i ∈ s, m i) := by sorry
