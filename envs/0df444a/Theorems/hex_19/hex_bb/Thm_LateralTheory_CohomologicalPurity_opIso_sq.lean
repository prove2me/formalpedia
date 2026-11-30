-- Prove2me | Theorems.hex_19.hex_bb.Thm_LateralTheory_CohomologicalPurity_opIso_sq
-- name    : LateralTheory.CohomologicalPurity.opIso_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:22.653034+00:00
-- url     : https://prove2.me/theorems/19bb2ff7-b197-4b67-a957-2573fd261457
-- title:
--   Cohomological Purity: op Iso sq
-- statement:
--   The Cohomological Purity construction uses the op Iso sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L37-L46

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.opIso_sq {R S : CommRingCat.{0}} (ψ : R ⟶ S) (g : R) (g' : S) (hg : ψ.hom g = g')
    (U : (Spec R).Opens) (hU : U = PrimeSpectrum.basicOpen g)
    (U' : (Spec S).Opens) (hU' : U' = PrimeSpectrum.basicOpen g')
    (h : U' ≤ Spec.map ψ ⁻¹ᵁ U) :
    (Spec.map ψ).resLE U U' h =
      (opIso g' U' hU').hom ≫ Spec.map (CommRingCat.ofHom (awMap ψ.hom g g' hg)) ≫ (opIso g U hU).inv := by sorry
