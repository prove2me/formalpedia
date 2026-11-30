-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.mem_genPiece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:12:16.749002+00:00
-- url     : https://prove2.me/submissions/90aed886-588f-4f1c-a735-fa7c4f01672c

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {F : GMod B R k} {T : Finset F.M} {dg : F.M → Deg k} {m : Deg k}
    {x : F.M} (hx : x ∈ T) {a : R} (ha : a ∈ 𝒜 (m - dg x)) : a • x ∈ genPiece 𝒜 F T dg m :=
  Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx ⟨a, ha, rfl⟩)
end Formalism.MainNotions.V.Pf.V2.Calc
