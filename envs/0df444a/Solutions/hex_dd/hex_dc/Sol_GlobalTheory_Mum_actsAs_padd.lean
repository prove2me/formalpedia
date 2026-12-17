-- Prove2me | solution 1 for GlobalTheory.Mum.actsAs_padd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:16:52.265063+00:00
-- url     : https://prove2.me/submissions/4cef13c6-b28f-4300-a597-bfc7086537fd

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_NeTopOfAdmissibleBase
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Theorems.hex_ed.hex_f3.Thm_GlobalTheory_Mum_pull_padd
import Theorems.hex_0c.hex_2f.Thm_P2M_GlobalTheory_Mum_comp_padd__633f9c535845
import Theorems.hex_a2.hex_21.Thm_GlobalTheory_Mum_padd_comp_hom
import Theorems.hex_af.hex_cc.Thm_GlobalTheory_Mum_torusEndOf_padd
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_18.hex_fd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_comp_padd__f5517b89e58c
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) {b b' : D.toPre.P.A ⟶ D.toPre.P.A} {h h' : D.toPre.X → D.toPre.X} {g g' : G ⟶ G}
    (hg : ActsAs U b h g) (hg' : ActsAs U b' h' g') : ActsAs U (padd _ b b') (h + h') (padd G g g') := by
  intro e
  obtain ⟨q1, t, ht, i1⟩ := hg e
  obtain ⟨q2, t', ht', i2⟩ := hg' e
  have := (U.gt e).q_hom
  have := (U.gt e).i_hom
  refine ⟨?_, padd _ t t', torusEndOf_padd ht ht', ?_⟩
  · rw [pull_padd, pull_padd, padd_comp_hom, q1, q2, comp_padd']
  · rw [pull_padd, comp_padd', i1, i2, padd_comp_hom]
end GlobalTheory.Mum
