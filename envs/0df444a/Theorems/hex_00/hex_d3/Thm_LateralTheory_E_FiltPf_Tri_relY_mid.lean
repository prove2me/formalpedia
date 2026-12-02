-- Prove2me | Theorems.hex_00.hex_d3.Thm_LateralTheory_E_FiltPf_Tri_relY_mid
-- name    : LateralTheory.E.FiltPf.Tri.relY_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:19.578303+00:00
-- url     : https://prove2.me/theorems/00d36098-eb18-5a09-8841-5608a038916b
-- title:
--   Tri: rel Y mid
-- statement:
--   The Tri construction uses the rel Y mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltPf.lean#L29-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltPf.lean#L29-L76

import Definitions.hex_7f.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_TruncationPieces
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces
open LateralTheory LateralTheory.E LateralTheory.E.FiltPf
open LateralTheory.E.FiltPf.Tri
open Pretriangulated
universe u v
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (CategoryTheory.shiftFunctor D n)] [Pretriangulated D]

theorem LateralTheory.E.FiltPf.Tri.relY_mid (T₁ T₂ : Triangle D) (h₁ : T₁ ∈ distTriang D) (h₂ : T₂ ∈ distTriang D) (φ : T₁ ⟶ T₂)
    (Y : ℤ → D) (e : ∀ n, Y n ≅ (Y (n - 1))⟦(1 : ℤ)⟧) (n : ℤ)
    (ha : RelY Y n φ.hom₁) (hc : RelY Y n φ.hom₃) : RelY Y n φ.hom₂ := by sorry
