-- Prove2me | solution 1 for Formalism.L2.G.Model.be_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:25.472337+00:00
-- url     : https://prove2.me/submissions/3a86fd06-1f62-44ad-ba38-477138484918

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution {Kf O : Type} [Field Kf] [CommRing O] [Algebra O Kf] {n' m : ℕ} (p r : ℕ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (F : Vsp Kf lam0) {n : ℕ} (c : Fin n → O)
    (G : Fin n → Module.Dual Kf (Vsp Kf lam0)) :
    be p r lam0 F (∑ l, c l • G l) = ∑ l, algebraMap O Kf (c l) * be p r lam0 F (G l) := by
  unfold be
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.smul_apply, Algebra.smul_def]
end Formalism.L2.G.Model
