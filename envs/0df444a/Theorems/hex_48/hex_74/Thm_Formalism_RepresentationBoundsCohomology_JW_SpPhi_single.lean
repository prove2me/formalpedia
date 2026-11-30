-- Prove2me | Theorems.hex_48.hex_74.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_single
-- name    : Formalism.RepresentationBoundsCohomology.JW.SpPhi.single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:47:57.741713+00:00
-- url     : https://prove2.me/theorems/48742251-d477-5419-8d15-39b8143f6060
-- title:
--   Sp Phi: single
-- statement:
--   The Sp Phi construction uses the single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L103-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L103-L135

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.JW.SpPhi.single [DecidableEq ι] (φs : As →+* As)
    (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    (hG : GenO O jS) {b : Fin r → ι → D} (hb : BasisN W jS b) (i : ι) (z : D)
    (hz : z ∈ Submodule.span A (W.φ i '' (W.N (pr i) : Set D))) :
    SpPhi W jS b (Pi.single i z) := by sorry
