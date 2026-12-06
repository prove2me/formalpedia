-- Prove2me | solution 1 for GlobalTheory.T.coboundary_deRham_of_coboundary_semistable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:12:13.591713+00:00
-- url     : https://prove2.me/submissions/4475e9f2-67ee-4bee-b205-72a76d861262

import Mathlib
import Definitions.hex_9c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDeRhamOfCoboundarySemistable
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDeRhamOfCoboundarySemistableStatement
import Theorems.hex_1e.hex_41.Thm_GlobalTheory_cocycle_dies_dR_of_dies_st


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V) (c : ↥(GK K) → V) (z : V ⊗[ℚ_[l]] Bst P), (∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bst P) = stRep P ρ g z - z) → ∃ b : V ⊗[ℚ_[l]] P.R.BdR, ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) = actVdR (P.PD K) ρ g b - b := by
  first | exact @GlobalTheory.cocycle_dies_dR_of_dies_st | exact GlobalTheory.cocycle_dies_dR_of_dies_st | (intros; apply GlobalTheory.cocycle_dies_dR_of_dies_st <;> assumption)
end _root_.GlobalTheory.T
