-- Prove2me | Theorems.hex_05.hex_8a.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_fmat
-- name    : Formalism.L2.SG.Pf.AllRowsRedKerA.hhat_fmat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:45:17.922091+00:00
-- url     : https://prove2.me/theorems/058a48a4-1087-4d84-873b-9fcad04e9626
-- title:
--   All Rows Red Ker A: hhat fmat
-- statement:
--   The All Rows Red Ker A construction uses the hhat fmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L270-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L270-L273

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.AllRowsRedKerA.hhat_fmat (x : I.Gf) (y z : Fin I.n → I.E ⊗[I.F] Af I.F) :
    hhat I (I.fmat x *ᵥ y) (I.fmat x *ᵥ z) = hhat I y z := by sorry
