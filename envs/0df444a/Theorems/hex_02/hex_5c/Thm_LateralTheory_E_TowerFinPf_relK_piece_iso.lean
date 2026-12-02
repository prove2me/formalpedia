-- Prove2me | Theorems.hex_02.hex_5c.Thm_LateralTheory_E_TowerFinPf_relK_piece_iso
-- name    : LateralTheory.E.TowerFinPf.relK_piece_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:03.269728+00:00
-- url     : https://prove2.me/theorems/025c5ab9-e2fc-5fd3-b20d-a1dd4aed58aa
-- title:
--   Tower Fin Pf: rel K piece iso
-- statement:
--   The Tower Fin Pf construction uses the rel K piece iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L48-L55

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)

theorem LateralTheory.E.TowerFinPf.relK_piece_iso {K L K' L' : Cx R} (f : K ⟶ L) (g : K' ⟶ L') (p : ℕ)
    (α : K'.X (-(p : ℤ)) ≅ K.X (-(p : ℤ))) (β : L'.X (-(p : ℤ)) ≅ L.X (-(p : ℤ)))
    (w : g.f (-(p : ℤ)) ≫ β.hom = α.hom ≫ f.f (-(p : ℤ))) (h : RelK R F n (pieceC R f p)) :
    RelK R F n (pieceC R g p) := by sorry
