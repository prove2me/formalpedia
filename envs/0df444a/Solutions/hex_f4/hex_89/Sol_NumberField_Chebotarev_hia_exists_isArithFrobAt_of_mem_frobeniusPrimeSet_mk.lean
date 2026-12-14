-- Prove2me | solution 1 for NumberField.Chebotarev.hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:00:05.011833+00:00
-- url     : https://prove2.me/submissions/aa55ec3e-b131-45bd-bf60-ed241ffecbc0

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge

set_option autoImplicit false


section

open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u







/-- A representative of the selected conjugacy class acts as arithmetic Frobenius
at a prime above the chosen prime. The argument is taken from Tau Ceti. -/
theorem _root_.solution
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    (h : P ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : P.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.1 := by
  obtain ⟨hur, hC⟩ := h
  let Q₀ : P.asIdeal.primesOver (𝓞 L) := Classical.choice inferInstance
  let _ : Q₀.1.IsPrime := Q₀.2.1
  let _ : Q₀.1.LiesOver P.asIdeal := Q₀.2.2
  let _ : Algebra.IsUnramifiedAt (𝓞 K) Q₀.1 := hur Q₀.1
  let σ₀ := arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q₀.1
  have hσ₀ : IsArithFrobAt (𝓞 K) σ₀ Q₀.1 := IsArithFrobAt.arithFrobAt _ _ _
  have hconj : IsConj σ₀ σ := ConjClasses.mk_eq_mk_iff_isConj.mp
    ((artinSymbol_eq_mk_of_isArithFrobAt P.asIdeal hur Q₀ σ₀ hσ₀).symm.trans hC)
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  exact ⟨Ideal.primesOver.mk P.asIdeal (τ • Q₀), hτ ▸ hσ₀.conj τ⟩

end NumberField.Chebotarev
end
