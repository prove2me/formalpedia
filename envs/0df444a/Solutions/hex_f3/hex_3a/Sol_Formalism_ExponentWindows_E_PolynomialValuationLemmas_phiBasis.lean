-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.phiBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:17:36.152243+00:00
-- url     : https://prove2.me/submissions/b432de4c-6416-447a-86dc-63f67087db89

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_fd.hex_84.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_QQ_of_dvd
import Theorems.hex_85.hex_52.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_basis_of_QQ
import Theorems.hex_58.hex_21.Thm_Formalism_ExponentWindows_E_Prim_QQ_it
import Theorems.hex_97.hex_f4.Thm_Formalism_ExponentWindows_E_Prim_itAlg_apply
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {l : O} (hl : ¬ IsUnit l)
    [IsAdicComplete (Ideal.span {l}) O] (B : Base O) (hd : l ∣ (B.ℓ : O)) (h1 : 1 ≤ B.ℓ)
    (h3 : B.E3) (k : ℕ) : B.PhiBasis k := by
  have hQ : Prim.QQ l (Prim.itAlg B.φ k X) (B.ℓ ^ k) := by
    rw [Prim.itAlg_apply]
    exact QQ_of_dvd hd (Prim.QQ_it h3 h1 k)
  have h := basis_of_QQ hl (Prim.itAlg B.φ k) (Nat.one_le_pow _ _ h1) hQ
  simp only [Prim.itAlg_apply] at h
  exact h
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
