-- Prove2me | Theorems.hex_07.hex_0e.Thm_P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
-- name    : P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:26:55.311027+00:00
-- url     : https://prove2.me/theorems/070eaa27-8e33-4a43-99a8-f8e07e887b59
-- title:
--   P2 M Formalism L2 SG Pf Kpp Red W Wq mul  a41cba08a241: P2 M Formalism L2 SG Pf Kpp Red W Wq mul  a41cba08a241
-- statement:
--   The P2 M Formalism L2 SG Pf Kpp Red W Wq mul  a41cba08a241 construction uses the P2 M Formalism L2 SG Pf Kpp Red W Wq mul  a41cba08a241 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean#L69-L71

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

theorem P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241 {t : I.E ⊗[I.F] Af I.F} (ht : t ∈ Wq I w) {s : I.E ⊗[I.F] Af I.F} (hs : s ∈ IntAf I.F I.E) :
    t * s ∈ Wq I w := by sorry

alias «Formalism».«L2».«SG».«Pf».«KppRedW».«Wq_mul'» := P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
