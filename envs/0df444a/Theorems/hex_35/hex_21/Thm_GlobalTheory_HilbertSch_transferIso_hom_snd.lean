-- Prove2me | Theorems.hex_35.hex_21.Thm_GlobalTheory_HilbertSch_transferIso_hom_snd
-- name    : GlobalTheory.HilbertSch.transferIso_hom_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:06:39.269926+00:00
-- url     : https://prove2.me/theorems/352183d3-4ce8-5921-a787-d0f7d2b36b30
-- title:
--   Hilbert Sch: transfer Iso hom snd
-- statement:
--   The Hilbert Sch construction uses the transfer Iso hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertSchemeRepresentableOfIso.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertSchemeRepresentableOfIso.lean#L27-L31

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_30.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertSchemeRepresentableOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbertSch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem GlobalTheory.HilbertSch.transferIso_hom_snd {S Z S' Z' : Scheme.{0}} (z : Z ⟶ S) (z' : Z' ⟶ S') (eS : S' ≅ S) (eZ : Z' ≅ Z)
    (hsq : eZ.hom ≫ z = z' ≫ eS.hom) {T : Scheme.{0}} (g' : T ⟶ S') (g : T ⟶ S) (hg : g' ≫ eS.hom = g) :
    (transferIso z z' eS eZ hsq g' g hg).hom ≫ pullback.snd z g = pullback.snd z' g' := by sorry
