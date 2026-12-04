-- Prove2me | Theorems.hex_23.hex_a2.Thm_P2M_Formalism_L2_SG_Pf_KppChar_not_both__80a9f395e5e8
-- name    : P2M_Formalism_L2_SG_Pf_KppChar_not_both__80a9f395e5e8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:04.142187+00:00
-- url     : https://prove2.me/theorems/23a2f403-4dc8-5914-a529-d0c3592bec62
-- title:
--   P2 M Formalism L2 SG Pf Kpp Char not both  80a9f395e5e8: P2 M Formalism L2 SG Pf Kpp Char not both  80a9f395e5e8
-- statement:
--   The P2 M Formalism L2 SG Pf Kpp Char not both  80a9f395e5e8 construction uses the P2 M Formalism L2 SG Pf Kpp Char not both  80a9f395e5e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppCharA.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppCharA.lean#L53-L59

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_2d.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppCharA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppChar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf Formalism.L2.SG.Pf.AllRowsRedKerA
  Formalism.L2.SG.Pf.AllRowsRedKer Formalism.L2.SG.Pf.KppRedW
variable {D : D7} (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_KppChar_not_both__80a9f395e5e8 (P : Ideal (𝓞 X.B.I.E)) (hP : P ≠ ⊤) {k k' : Fin 2} (hk : k ≠ k')
    (h0 : ((D.host.g k : ℕ) : 𝓞 X.B.I.E) ∈ P) (h1 : ((D.host.g k' : ℕ) : 𝓞 X.B.I.E) ∈ P) : False := by sorry

alias «Formalism».«L2».«SG».«Pf».«KppChar».«not_both'» := P2M_Formalism_L2_SG_Pf_KppChar_not_both__80a9f395e5e8
