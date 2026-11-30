-- Prove2me | solution 1 for GlobalTheory.SecCount.exists_field_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:02:45.523512+00:00
-- url     : https://prove2.me/submissions/e72fa791-4b2f-4bac-9c90-52cd6d87438c

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial
namespace GlobalTheory.SecCount
theorem _root_.solution {A : Type} [CommRing A] (𝔮 : Ideal A) (h : 𝔮.IsPrime) :
    ∃ (L : Type) (_ : Field L) (ρ : A →+* L), ∀ x ∈ 𝔮, ρ x = 0 :=
  ⟨FractionRing (A ⧸ 𝔮), inferInstance, (algebraMap (A ⧸ 𝔮) _).comp (Ideal.Quotient.mk 𝔮), fun x hx => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]⟩
end GlobalTheory.SecCount
