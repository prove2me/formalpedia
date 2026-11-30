-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.FA_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:20:37.6292+00:00
-- url     : https://prove2.me/submissions/a7cca7cf-3657-46d7-9f65-682433da4c44

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_c9.hex_3b.Thm_Formalism_ExponentWindows_G_BR_Fy_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hρ : ∀ a : O, ρ (PowerSeries.C a) =
      PowerSeries.C (algebraMap LL Ks (algebraMap O LL a))) (v : Fin r → O) :
    FA LL lam ρ (cst v) = cstD Ks (∑ k, algebraMap O LL (v k) • lam k) := by
  unfold FA cst
  simp only [hρ]
  exact Fy_const lam _
end Formalism.ExponentWindows.G.BR
