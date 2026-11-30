-- Prove2me | Theorems.hex_0b.hex_d2.Thm_LateralTheory_E_ImageInPf_image_in_qc
-- name    : LateralTheory.E.ImageInPf.image_in_qc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:23.033284+00:00
-- url     : https://prove2.me/theorems/0bd218ee-9f70-56b4-b7dd-fd27419af991
-- title:
--   Image In Pf: image in qc
-- statement:
--   The Image In Pf construction uses the image in qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L64-L74

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf

theorem LateralTheory.E.ImageInPf.image_in_qc {V Y Z : Scheme.{0}} (γ : V ⟶ Y) [QuasiCompact γ] (O : Y.Opens) (t : Z ⟶ O.toScheme)
    (a : (γ ⁻¹ᵁ O).toScheme ⟶ Z) [IsClosedImmersion t] (h : a ≫ t = γ ∣_ O) :
    ∃ b : (γ.imageι ⁻¹ᵁ O).toScheme ⟶ Z, b ≫ t = γ.imageι ∣_ O := by sorry
