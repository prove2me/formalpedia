-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.IAT.exists_not_mem_valuation_div_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:59.498847+00:00
-- url     : https://prove2.me/submissions/a4645820-a7d8-48f0-8b77-1872c2a37fc4

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_b9.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayLoc
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (v0 p : HeightOneSpectrum (𝓞 F)) (hne : v0 ≠ p) (N : ℤ) (hN : N ≠ 0) :
    ∃ s : 𝓞 F, s ∉ p.asIdeal ∧ v0.valuation F (algebraMap (𝓞 F) F s / (N : F)) ≤ 1 := by
  have hN' : ((N : 𝓞 F)) ≠ 0 := Int.cast_ne_zero.2 hN
  have hv : v0.intValuation (N : 𝓞 F) =
      WithZero.exp (-(multiplicity v0.asIdeal (Ideal.span {((N : 𝓞 F))}) : ℤ)) :=
    v0.intValuation_eq_exp_neg_multiplicity hN'
  have hnot : ¬ (v0.asIdeal ^ (multiplicity v0.asIdeal (Ideal.span {((N : 𝓞 F))})) ≤ p.asIdeal) := by
    intro h
    have := p.isPrime
    have h1 : v0.asIdeal ≤ p.asIdeal := Ideal.IsPrime.le_of_pow_le h
    exact hne (HeightOneSpectrum.ext (v0.isMaximal.eq_of_le p.isPrime.ne_top h1))
  obtain ⟨s, hs, hsp⟩ := Set.not_subset.1 hnot
  refine ⟨s, hsp, ?_⟩
  have hNF : (N : F) = algebraMap (𝓞 F) F (N : 𝓞 F) := (map_intCast _ N).symm
  rw [hNF, map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hv]
  rw [div_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]
  exact (v0.intValuation_le_pow_iff_mem s _).2 hs
end PI.UnitaryGroupMassFormula.IAT
