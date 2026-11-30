-- Prove2me | Theorems.hex_48.hex_5a.Thm_LateralTheory_E_LeafTensMonoPf_lift_compat
-- name    : LateralTheory.E.LeafTensMonoPf.lift_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:40.976289+00:00
-- url     : https://prove2.me/theorems/485ab252-ef34-5297-9640-74ea630eb461
-- title:
--   Leaf Tens Mono Pf: lift compat
-- statement:
--   The Leaf Tens Mono Pf construction uses the lift compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensMonoPf.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensMonoPf.lean#L58-L67

import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensMonoPf
open LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafTensMonoPf.lift_compat {I J K K' : Cx R} (σ : Pair I J K) (ν : Pair I J K') (ι : K ⟶ K')
    (h : ∀ (U : Scheme.{0}) (s t w : ℤ) (hw : s + t = w) (a : Sec (I.X s) U) (b : Sec (J.X t) U),
      Sec.map (ι.f w) (σ.mul U s t w hw a b) = ν.mul U s t w hw a b) (U : Scheme.{0}) (w : ℤ) (x : Tens I J U w) :
    Sec.map (ι.f w) (σ.lift U w x) = ν.lift U w x := by sorry
