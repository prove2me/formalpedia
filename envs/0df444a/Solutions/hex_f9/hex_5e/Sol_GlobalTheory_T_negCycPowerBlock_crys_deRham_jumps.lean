-- Prove2me | solution 1 for GlobalTheory.T.negCycPowerBlock_crys_deRham_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:33.726811+00:00
-- url     : https://prove2.me/submissions/71266ea6-5800-4143-8368-c9f3b6a052d1

import Mathlib
import Definitions.hex_a0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumps
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumpsStatement
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_negCycBlock_jumps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) (t : ℕ) (ρ : Representation ↥LL.1 ↥(GK K) (Fin t → ↥LL.1)), (∀ g v (c : Fin t), ρ g v c = (((cycLL (P.PD K) ↥LL.1 g)⁻¹ ^ (c : ℕ) : (↥LL.1)ˣ) : ↥LL.1) * v c) → IsCrys (P.PD K) ρ ∧ IsDR (P.PD K) ρ ∧ ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ), multV (P.PD K) ρ τ a = if 0 ≤ a ∧ a < (t : ℤ) then 1 else 0 := by
  first | exact @GlobalTheory.negCycBlock_jumps | exact GlobalTheory.negCycBlock_jumps | (intros; apply GlobalTheory.negCycBlock_jumps <;> assumption)
end _root_.GlobalTheory.T
