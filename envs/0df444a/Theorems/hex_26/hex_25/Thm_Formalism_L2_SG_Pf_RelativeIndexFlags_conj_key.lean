-- Prove2me | Theorems.hex_26.hex_25.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.conj_key
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:10:20.151047+00:00
-- url     : https://prove2.me/theorems/262594ad-5f3a-59f5-9830-af105dc23a05
-- title:
--   Relative Index Flags: conj key
-- statement:
--   The Relative Index Flags construction uses the conj key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/LoUniConjTranspose.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/LoUniConjTranspose.lean#L39-L46

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_fd.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_Development
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_04.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_ExistsUpUni
import Definitions.hex_4f.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_LoUniConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {K : Type*} [Field K] [StarRing K]

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.conj_key (l1 l2 v : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    ((l2⁻¹ * v⁻¹ * l1 : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((l1⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) * X * (l1 : Matrix (Fin n) (Fin n) K)) *
        (((l2⁻¹ * v⁻¹ * l1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (l2⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) *
        ((v⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) * X * (v : Matrix (Fin n) (Fin n) K)) *
        (l2 : Matrix (Fin n) (Fin n) K) := by sorry
