-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.sign_pos_of_isTowerOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:55:10.757303+00:00
-- url     : https://prove2.me/submissions/28931165-e55f-4551-b357-e434805e148a

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.TowerOfTest
theorem _root_.solution {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    {T : Top.RootTower (CMType H) (D.p + D.q)} (h : IsTowerOf Y T) : 1 ≤ D.p ∧ 1 ≤ D.q ∧ Nonempty Y.X := by
  obtain ⟨o, -⟩ := h
  have h1 := T.j_pos
  have h2 := T.j_lt
  rw [o.j_eq] at h1 h2
  obtain ⟨k⟩ := T.neC
  exact ⟨h1, by omega, ⟨genPt (o.Fx k).ξf⟩⟩
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
