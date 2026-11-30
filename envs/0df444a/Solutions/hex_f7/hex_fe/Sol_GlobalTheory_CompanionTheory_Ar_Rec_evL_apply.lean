-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.evL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:54:35.065591+00:00
-- url     : https://prove2.me/submissions/cb6807fd-8ecf-421d-8943-a43e24612eb8

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_DefiniteFormStabilizerFiniteAwayFromP
import Definitions.hex_34.hex_66.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EvLApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c}
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution (h : GenFrEx Xo c) (Z : Comp Xo c) (f : Rul Xo c) : evL h Z f = evC h Z f := rfl
end GlobalTheory.CompanionTheory.Ar.Rec
