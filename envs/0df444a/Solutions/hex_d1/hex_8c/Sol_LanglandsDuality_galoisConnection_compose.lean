-- Prove2me | solution 1 for LanglandsDuality.galoisConnection_compose
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:17.167878+00:00
-- url     : https://prove2.me/submissions/a6a54f09-19f5-4d1e-b3f1-ea5d67afc85a

import Mathlib
import Definitions.hex_c5.hex_6f.Def_LanglandsDuality_Framework
open LanglandsDuality
theorem solution {A B C : Type} [Preorder A] [Preorder B] [Preorder C]
    (f : A → B) (g : B → A) (h : B → C) (k : C → B)
    (hfg : GaloisConnection f g) (hhk : GaloisConnection h k) :
    GaloisConnection (h ∘ f) (g ∘ k) := by
  exact hfg.compose hhk

