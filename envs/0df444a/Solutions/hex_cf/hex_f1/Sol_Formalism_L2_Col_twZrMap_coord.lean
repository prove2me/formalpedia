-- Prove2me | solution 1 for Formalism.L2.Col.twZrMap_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:05.12706+00:00
-- url     : https://prove2.me/submissions/84b4d37c-d71a-4cfe-87ca-d48d1286f6b4

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_Col_ciInX_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : (Fin n → E) →ₗ[E] (Fin n → E)) (v : Fin (n + c) → E) (l : Fin (n + c)) :
    twZrMap g v l = if h : l.1 < n then g (twZrPr v) ⟨l.1, h⟩ else v l := by
  rw [twZrMap_apply]
  show Loc.inX E n c _ l + (v l - Loc.inX E n c _ l) = _
  rw [ciInX_apply, ciInX_apply]
  split_ifs with h
  · have : twZrPr (c := c) v ⟨l.1, h⟩ = v l := by
      show v (Fin.castAdd c ⟨l.1, h⟩) = v l
      rfl
    rw [this]
    ring
  · ring
end Formalism.L2.Col
