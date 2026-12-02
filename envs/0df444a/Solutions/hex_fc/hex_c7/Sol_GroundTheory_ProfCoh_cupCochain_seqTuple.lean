-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupCochain_seqTuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:17.400086+00:00
-- url     : https://prove2.me/submissions/3ec33cb5-c341-4b18-afd2-e4694c63e445

import Mathlib
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_fc.hex_6c.Def_GroundTheory_TateCohomology_CupCochains
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Theorems.hex_81.hex_29.Thm_GroundTheory_ProfCoh_partialProd_seqTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct Finset GroundTheory.GroupCoh
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] {A B : Rep.{u} k Γ}
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (F : (Fin r → Γ) → A)
    (E : (Fin s → Γ) → B) (Y : ℕ → Γ) :
    cupCochain h F E (seqTuple n Y) =
      F (seqTuple r Y) ⊗ₜ[k] B.ρ (seqProd Y r) (E (seqTuple s fun l => Y (r + l))) := by
  rw [cupCochain_apply, partialProd_seqTuple]
  rfl
end GroundTheory.ProfCoh
