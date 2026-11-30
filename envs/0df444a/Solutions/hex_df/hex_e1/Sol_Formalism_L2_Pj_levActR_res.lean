-- Prove2me | solution 1 for Formalism.L2.Pj.levActR_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:02.60791+00:00
-- url     : https://prove2.me/submissions/71598508-ce00-489e-bf8b-c482dca11c39

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace Formalism.L2.Pj
theorem _root_.solution {c c' : Coeff l} (hle : c.F ≤ c'.F) {G : Type}
    (lev : G → (Dw.La →ₗ[𝓞 E] Dw.La) × (Dw.La →ₗ[𝓞 E] Dw.La)) (g : G) {S : Type} [CommRing S]
    [Algebra c.F S] [Algebra c'.F S] (h : AlgOver c c' hle S) {y y' : FrPt Xo c' S}
    (hy : levActR (Xo := Xo) (c := c') lev g y y') :
    levActR (Xo := Xo) (c := c) lev g (y.res hle h) (y'.res hle h) := by
  obtain ⟨ρ, ν, hi, hl, hm⟩ := hy
  exact ⟨ρ, ν, hi, hl, hm⟩
end Formalism.L2.Pj
