-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_indep_of_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:29.092095+00:00
-- url     : https://prove2.me/submissions/86eab971-dc7f-4027-8273-655ac3f305bf

import Mathlib
import Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
import Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section
import Theorems.hex_f2.hex_28.Thm_WeilConjectures_Etale_relativeChartAt_baseChange
import Theorems.hex_50.hex_16.Thm_WeilConjectures_Etale_relativeChartData_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_indep_of_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Reduction of the independence of the chart trace to the case of an algebraically closed field -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (hK : ∀ {Xs : Scheme.{0}} [TopologicalSpace.NoetherianSpace Xs]
      (us vs : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)))
      [Flat us] [LocallyOfFinitePresentation us] [LocallyQuasiFinite us]
      [Flat vs] [LocallyOfFinitePresentation vs] [LocallyQuasiFinite vs]
      {fs : Xs ⟶ Spec (.of K)} [SmoothOfRelativeDimension d fs]
      (hus : us ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs)
      (hvs : vs ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs)
      (aus : Model us) [IsFinite aus.p] (haus : LocallyProjective K aus.p)
      (avs : Model vs) [IsFinite avs.p] (havs : LocallyProjective K avs.p)
      (Cs C's : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))))
      (hCs : LocallyProjective K Cs.p) (hC's : LocallyProjective K C's.p)
      (cs : Model fs) (hcs : LocallyProjective K cs.p),
      relativeChartAt ℓ hℓ K d us aus haus Cs hCs hus cs hcs = relativeChartAt ℓ hℓ K d vs avs havs C's hC's hvs cs hcs)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension d f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A d u au hau C hC hu c hc = relativeChartAt ℓ hℓ A d v av hav C' hC' hv c hc := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine NatTrans.ext (funext fun ν ↦ ?_)
  apply eq_of_pullback_rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  intro x hx
  obtain ⟨φ, rfl⟩ := exists_algHom_of_section x hx
  obtain ⟨Xs, vX, us, vs, fs, aus, avs, Cs, C's, cs, vPu, vPv, vPC, vPC', vPc, hN, h1, h2, h3, h4, h5, h6, h7,
    hfu, hpu, hfv, hpv, hpC, hpC', hpc, hsu, hsv, hJu, hPu, hJv, hPv, hJC, hPC, hJC', hPC', hJc, hPc⟩ :=
    relativeChartData_fibre φ d u v hu hv au av C C' hC hC' c hc
  have hU := relativeChartAt_baseChange ℓ hℓ φ d u au hau C hC hu c hc us aus hpu Cs hpC hsu cs hpc
    hJu hPu hJC hPC hJc hPc ν
  have hV := relativeChartAt_baseChange ℓ hℓ φ d v av hav C' hC' hv c hc vs avs hpv C's hpC' hsv cs hpc
    hJv hPv hJC' hPC' hJc hPc ν
  have hK' := hK us vs hsu hsv aus hpu avs hpv Cs C's hpC hpC' cs hpc
  rw [hK'] at hU
  exact (cancel_mono _).mp (hU.trans hV.symm)

end WeilConjectures.Etale
end

end
