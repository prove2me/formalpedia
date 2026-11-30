-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.imaginary_root_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:27:51.387245+00:00
-- url     : https://prove2.me/submissions/f63c371b-f7cb-4016-aa1d-ef21cad9bd17

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
theorem _root_.solution : H.rt0 ≠ 0 := by
  intro h
  have h2 := H.sqrt_neg_disc_sq
  rw [h, zero_pow two_ne_zero, zero_eq_neg] at h2
  exact H.d_prime.ne_zero (by exact_mod_cast h2)
end ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
