-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RhoL_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:45.496716+00:00
-- url     : https://prove2.me/submissions/8e8bc642-555f-430a-b715-3649387b91eb

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_13.hex_aa.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoGE_mono
import Theorems.hex_af.hex_46.Thm_Formalism_MainNotions_flipOneThree_Pf_lattice_count_mono_level
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_flipOneThree_Pf_lattice_count_prime_mono_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {t t' c : ℕ} {D D' X X' : ℝ} (ht : t ≤ t') (hD : D ≤ D') (hX : X' ≤ X)
    (h : RhoL R lam0 t c D X) : RhoL R lam0 t' c D' X' := by
  intro e he
  exact RhoGE_mono (lattice_count_mono_level R lam0 ht c e) (lattice_count_prime_mono_level R lam0 ht c e) hD hX (h e he)
end Formalism.MainNotions.flipOneThree.Pf
