-- Prove2me | solution 1 for Formalism.L2.SG.HCReprodM.isKFin_of_mem_lowKSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:00:30.247311+00:00
-- url     : https://prove2.me/submissions/06ccbe89-2fff-4438-a57b-af02d30c5733

import Mathlib
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Theorems.hex_1b.hex_c0.Thm_Formalism_L2_SG_HCReprodM_finsetSup_kstable
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.BridgeCPX
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HCReprodM
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.SG.HCReprodM
theorem _root_.solution {lam : Fin n → ℝ} {w : H} (hw : w ∈ lowKSub ε lam σ) : IsKFin ε σ w := by
  unfold IsKFin lowKSub at *
  unfold IsKTypeOf at hw
  obtain ⟨s, hs, hws⟩ := (Submodule.mem_sSup_iff_exists_finset).1 hw
  obtain ⟨hfd, hst⟩ := finsetSup_kstable s (fun S hS => ⟨(hs hS).1, (hs hS).2.1⟩)
  have hws' : w ∈ s.sup (id : Submodule ℂ H → Submodule ℂ H) := by
    rw [Finset.sup_eq_iSup]
    exact hws
  exact ⟨_, hfd, hws', hst⟩
end Formalism.L2.SG.HCReprodM
