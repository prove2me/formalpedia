-- Prove2me | Theorems.hex_07.hex_fb.Thm_GlobalTheory_PolyOrigin_mapRingHom_isIntegral
-- name    : GlobalTheory.PolyOrigin.mapRingHom_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:09.709627+00:00
-- url     : https://prove2.me/theorems/07fb68a6-971f-5987-9f6c-1d08b1583bec
-- title:
--   Poly Origin: map Ring Hom is Integral
-- statement:
--   The Poly Origin construction uses the map Ring Hom is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleIntersectionSymmetry.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleIntersectionSymmetry.lean#L21-L43

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_60.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleIntersectionSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyOrigin

theorem GlobalTheory.PolyOrigin.mapRingHom_isIntegral {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (hf : f.IsIntegral) :
    (Polynomial.mapRingHom f).IsIntegral := by sorry
