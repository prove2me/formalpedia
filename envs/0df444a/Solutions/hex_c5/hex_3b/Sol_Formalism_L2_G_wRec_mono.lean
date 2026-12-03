-- Prove2me | solution 1 for Formalism.L2.G.wRec_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:29:21.538275+00:00
-- url     : https://prove2.me/submissions/557bdab7-2480-4a9b-a0d8-85f8ac0cb101

import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_c9.hex_94.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_LamMEqLamZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (D : D7) (u : D.what₂.Word) (g : D.R.Psi) (j : ℕ) : wRec D u g j ≤ wRec D u g (j + 1) := by
  have a := ((D.fm u).lam D.R.m (D.eTau.symm g)).anti
    (show (⟨D.R.k + (min j D.R.m - 1) * (D.R.t + 1), blkIdx_lt D.R j⟩ : Fin (D.R.N D.R.m)) ≤
      ⟨D.R.k + (min (j + 1) D.R.m - 1) * (D.R.t + 1), blkIdx_lt D.R (j + 1)⟩ from
      Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.mul_le_mul (by omega) le_rfl) _))
  exact neg_le_neg a
end Formalism.L2.G
