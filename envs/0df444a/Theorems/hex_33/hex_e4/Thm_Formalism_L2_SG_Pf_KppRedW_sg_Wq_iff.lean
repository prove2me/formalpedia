-- Prove2me | Theorems.hex_33.hex_e4.Thm_Formalism_L2_SG_Pf_KppRedW_sg_Wq_iff
-- name    : Formalism.L2.SG.Pf.KppRedW.sg_Wq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:33:17.085518+00:00
-- url     : https://prove2.me/theorems/33e4a02c-5821-52ee-a1ee-709add366741
-- title:
--   Kpp Red W: sg Wq iff
-- statement:
--   The Kpp Red W construction uses the sg Wq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L136-L139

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

theorem Formalism.L2.SG.Pf.KppRedW.sg_Wq_iff {t : I.E ⊗[I.F] Af I.F} : sg I t ∈ Wq I (wc I w) ↔ t ∈ Wq I w := by sorry
