-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lattice_count_prime_mono_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:36.560039+00:00
-- url     : https://prove2.me/submissions/232704f5-4046-4aeb-8c81-612d4234b4c6

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_d0.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_neg_mono
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne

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
theorem _root_.solution {t t' : ℕ} (h : t ≤ t') (c : ℕ) (e : Edge R.W R.Qq (m + 1)) :
    CCL' R lam0 t c e ≤ CCL' R lam0 t' c e := by
  unfold CCL'
  exact inf_le_inf_right _ (inf_le_inf_right _ (scale_neg_mono _ (RS.w_ne R) h _))
end Formalism.MainNotions.flipOneThree.Pf
