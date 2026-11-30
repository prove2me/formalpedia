-- Prove2me | Theorems.hex_19.hex_3d.Thm_Formalism_MainNotions_BridgeLemma_geo_main
-- name    : Formalism.MainNotions.BridgeLemma.geo_main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:05.696633+00:00
-- url     : https://prove2.me/theorems/193d9977-2618-5f1b-932d-1a11c544ca08
-- title:
--   Bridge Lemma: geo main
-- statement:
--   The Bridge Lemma construction uses the geo main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L681-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L681-L722

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}

theorem Formalism.MainNotions.BridgeLemma.geo_main (K : Type) [Field K] [Algebra K E] (F : FlagG S r T) (F' : FlagG S r T')
    (han : ∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X)
    (han' : ∀ y : S.V, (∀ a, S.hT (F'.fvec a) y = 0) → S.hT y y = 0 → y ∈ F'.X)
    (hrel : Relevant K F F') (hj : j ≤ r + 1)
    (hcase : (j ≤ r ∧ Dl F F' j ≠ 0) ∨ (j = r + 1 ∧ Gflag F F' ≠ 0)) (A A' : Matrix (Fin j) (Fin j) E)
    (hA : StrictUp A) (hA' : StrictUp A')
    (hR : Aᴴ * (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) +
      (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) * A' = 0) :
    Algebra.trace K E (supSum A) = Algebra.trace K E (supSum A') := by sorry
