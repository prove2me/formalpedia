-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.LitE.toX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:38.031492+00:00
-- url     : https://prove2.me/submissions/47094d99-fc48-472e-9012-367401629c02

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Theorems.hex_47.hex_98.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_LocGlob3G_toN
import Theorems.hex_47.hex_cf.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_DimFormulaE_toSig2
import Theorems.hex_a3.hex_32.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_lit6_toN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
open NumberField IsDedekindDomain
variable {D}
variable (D)
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
namespace LitE
theorem _root_.solution {D : D7} {V : VData D} {X : SymSp} {β cP cD : ℝ} {aD : ℕ} (h : LitE D V X β cP cD aD)
    (h16 : DeJongGenericFibrePoints D V) {C₃ : ℝ} {B₃ : ℕ} (h3 : Sig3CountE V C₃ B₃) : LitX D V C₃ B₃ (max cD 0) (max aD 1) :=
  let ⟨h0, h1, h2, h3', h4, h5, h6, h7, h8, h9, hB⟩ := h
  ⟨⟨h0, h1, h2, h3', h4, h5, h6.toN, h9, hB, h16⟩, h7.1, h3, h8.2.2.2.toSig2⟩
end LitE
end Formalism.MainNotions.UnitaryThreeHeightBounds
