-- Prove2me | Theorems.hex_26.hex_f4.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_syn_syn
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.hJ_syn_syn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:08:07.535147+00:00
-- url     : https://prove2.me/theorems/26f42c0a-aabe-5d7c-b734-1e902d2ec79f
-- title:
--   NH: h J syn syn
-- statement:
--   The NH construction uses the h J syn syn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FrMIsIsom.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FrMIsIsom.lean#L15-L24

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6f.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FrMIsIsom
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
variable {n r k : ℕ} {ε : Fin n → Bool} {e p : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {T : ℝ}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.hJ_syn_syn {w : Fin k → Fin n → ℂ} (F : Frm ε e p z w T) (α β : Fin r → ℂ) (γ : ℂ) (δ : Fin k → ℂ)
    (α' β' : Fin r → ℂ) (γ' : ℂ) (δ' : Fin k → ℂ) :
    hJ ε (syn e p z w T α β γ δ) (syn e p z w T α' β' γ' δ') =
      ∑ a, α' a * conj (β a) + ∑ a, β' a * conj (α a) + (-γ' / (T : ℂ)) * conj γ + ∑ j, δ' j * conj (δ j) := by sorry
