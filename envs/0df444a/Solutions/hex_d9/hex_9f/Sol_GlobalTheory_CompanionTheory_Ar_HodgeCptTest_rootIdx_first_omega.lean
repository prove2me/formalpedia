-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootIdx_first_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:29:09.874078+00:00
-- url     : https://prove2.me/submissions/06508d3a-f48a-4efe-a803-1b839651cefb

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeCptTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.CompanionTheory.Ar.HodgeCptTest
theorem _root_.solution (D : Datum H) (τ : CMType H) (hq : 0 < D.q) :
    HodgeCpt.rootIdx D (τ, ⟨D.p, by omega⟩) = ⟨.inr τ, ⟨D.q - 1, by show _ < D.q; omega⟩⟩ ∧
      HodgeCpt.rootSgn D (τ, ⟨D.p, by omega⟩) = -1 := by
  constructor
  · unfold HodgeCpt.rootIdx
    rw [dif_neg (by simp)]
    congr 1
    exact Fin.ext (by show D.p + D.q - 1 - D.p = D.q - 1; omega)
  · simp [HodgeCpt.rootSgn]
end GlobalTheory.CompanionTheory.Ar.HodgeCptTest
