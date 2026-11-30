-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.lam_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:25.096407+00:00
-- url     : https://prove2.me/submissions/13c7eedf-ef5e-4d55-9d07-d51a87accda3

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_85.hex_bc.Thm_Formalism_ExponentWindows_isSat_pow_of_unitDist
import Theorems.hex_cc.hex_32.Thm_Formalism_ExponentWindows_prod_dvd_of_coprimeRat
import Theorems.hex_0d.hex_d8.Thm_P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hp : DistinguishedFamily ϖ ℓ ell p) (K : ℕ → ℕ) (Y : PowerSeries O) (h : ∀ s < ell, p s ^ K s ∣ Y) :
    abelian₂ p K ell ∣ Y := by
  unfold abelian₂
  apply prod_dvd_of_coprimeRat ϖ (Finset.range ell) (fun s => p s ^ K s)
  · intro s hs
    exact isSat_pow_of_unitDist ϖ hϖ _ _ (hp.1 s (Finset.mem_range.1 hs)) _
  · intro s hs t ht hne
    exact coprimeRat₂_pow_pow ϖ _ _ (hp.2 s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht) hne) _ _
  · intro s hs
    exact h s (Finset.mem_range.1 hs)
end Formalism.ExponentWindows.E.LC
