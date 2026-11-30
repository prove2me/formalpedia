-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.KG_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:57:03.153264+00:00
-- url     : https://prove2.me/submissions/5f663529-818b-4aa0-9dec-eaadd5c1e394

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {n : ℕ} {P : Type} [CommRing P]
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
theorem _root_.solution (c : ℤ) {hs hs' : ℕ → ℕ} {x x' : ℕ → Fin n → P} :
    ∀ t, (∀ j, j ≤ t → hs j = hs' j) → (∀ j, j < t → x j = x' j) → KG c hs x t = KG c hs' x' t
  | 0, _, _ => rfl
  | t + 1, h1, h2 => by
    show colStep c (hs t) (hs (t + 1)) (x t) (KG c hs x t) = colStep c (hs' t) (hs' (t + 1)) (x' t) (KG c hs' x' t)
    rw [solution c t (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega)), h1 t (by omega), h1 (t + 1) le_rfl,
      h2 t (by omega)]
end Formalism.MainNotions.ColumnSystems.Pf.Col
