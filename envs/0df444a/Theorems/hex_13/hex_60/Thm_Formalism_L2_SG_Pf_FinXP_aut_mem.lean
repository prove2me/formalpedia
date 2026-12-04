-- Prove2me | Theorems.hex_13.hex_60.Thm_Formalism_L2_SG_Pf_FinXP_aut_mem
-- name    : Formalism.L2.SG.Pf.FinXP.aut_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:25.265089+00:00
-- url     : https://prove2.me/theorems/1360fdab-0227-54b2-9b2d-51b8261dd30b
-- title:
--   Fin XP: aut mem
-- statement:
--   The Fin XP construction uses the aut mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L147-L151

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_07.hex_06.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_mem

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.Pf.FinXP.aut_mem {Λ : Submodule (𝓞 E) S.V} {φ : S.V ≃ₗ[E] S.V} (h : IsAutLam S Λ φ) {x : S.V} (hx : x ∈ Λ) : φ x ∈ Λ := by sorry
