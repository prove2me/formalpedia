-- Prove2me | solution 1 for GlobalTheory.HOneTwoLevel.isLocalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:07:20.580888+00:00
-- url     : https://prove2.me/submissions/f39e09ef-6789-42c8-bcd2-3f4380ef64da

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
import Theorems.hex_68.hex_fd.Thm_GlobalTheory_HOneTwoLevel_l_mem_max
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.HOneTwoLevel
theorem _root_.solution (N : NData R H what₂) (i : N.Loc) : IsLocalHom (algebraMap ℤ_[N.l i] (N.O i)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have ha' : a ∈ IsLocalRing.maximalIdeal ℤ_[N.l i] := (IsLocalRing.mem_maximalIdeal a).2 h
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at ha'
  obtain ⟨c, rfl⟩ := ha'
  have : algebraMap ℤ_[N.l i] (N.O i) (c * (N.l i : ℤ_[N.l i])) ∈ IsLocalRing.maximalIdeal (N.O i) := by
    rw [map_mul, map_natCast]; exact Ideal.mul_mem_left _ _ (l_mem_max N i)
  exact (IsLocalRing.mem_maximalIdeal _).1 this ha
end GlobalTheory.HOneTwoLevel
