-- Prove2me | Theorems.hex_0c.hex_e5.Thm_UpperTheory_V_Fr_PF_ent_mul
-- name    : UpperTheory.V.Fr.PF.ent_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:00.258368+00:00
-- url     : https://prove2.me/theorems/0ce506a7-5f7b-50c9-bfb8-1fb0cf301ceb
-- title:
--   PF: ent mul
-- statement:
--   The PF construction uses the ent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L43-L48

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}

theorem UpperTheory.V.Fr.PF.ent_mul (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) {i j k : Fin n} {x y : K}
    (hx : x ∈ Submodule.span C (Set.range fun g => r g i j))
    (hy : y ∈ Submodule.span C (Set.range fun g => r g j k)) :
    x * y ∈ Submodule.span C (Set.range fun g => r g i k) := by sorry
