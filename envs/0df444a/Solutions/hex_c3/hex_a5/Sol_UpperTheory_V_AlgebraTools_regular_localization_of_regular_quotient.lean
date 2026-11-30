-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.regular_localization_of_regular_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:22.653792+00:00
-- url     : https://prove2.me/submissions/9721d541-7493-48ab-811f-42e339783233

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_0c.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfQuot
import Definitions.hex_18.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotLoc
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaRegPrime
import Theorems.hex_67.hex_56.Thm_UpperTheory_V_AlgebraTools_exists_cotInd_of_regular_quotient
import Theorems.hex_ca.hex_b0.Thm_UpperTheory_V_AlgebraTools_regular_localization_cotInd
import Theorems.hex_d4.hex_23.Thm_UpperTheory_V_AlgebraTools_regular_quotient_cotInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (R ⧸ p)],
      IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) + ringKrullDim (R ⧸ p) = ringKrullDim R := by
  intro R _ _ p _ _
  obtain ⟨r, x, hx, hsp⟩ := exists_cotInd_of_regular_quotient R p
  obtain ⟨-, hdim, -⟩ := regular_quotient_cotInd R _ x hx
  obtain ⟨hh, hreg⟩ := regular_localization_cotInd R _ x hx p hsp.symm
  refine ⟨hreg, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hh, add_comm]
  rw [hsp] at hdim
  rw [← hdim]
  rfl
end UpperTheory.V.AlgebraTools
