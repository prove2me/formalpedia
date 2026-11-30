-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.twistSAB_symm_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:11.635921+00:00
-- url     : https://prove2.me/submissions/03c319b0-767c-4c41-a557-f9969a3add85

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_a5.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MapDomainRelationLiftCommutingSquare
import Theorems.hex_ff.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HostAut_s_symm_s
import Theorems.hex_39.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_HostAut_hostAut_symm_s_s
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_HostAut_hostAut_refl_s
import Theorems.hex_0f.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_twistSAB_eq_of_act
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_twistSAB_twistSAB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0})
    (t : SAB H S) (g : HostAut H) :
    twistSAB (twistSAB t g) g.symm = t ∧ twistSAB (twistSAB t g.symm) g = t ∧
      twistSAB t (HostAut.refl H) = t :=
  ⟨twistSAB_twistSAB t g g.symm g.s_symm_s, twistSAB_twistSAB t g.symm g g.hostAut_symm_s_s,
    twistSAB_eq_of_act t _ fun a => congrArg t.act.act (HostAut.hostAut_refl_s a)⟩
end GlobalTheory.CompanionTheory.Ar
