-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_isIso_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:30:48.843695+00:00
-- url     : https://prove2.me/submissions/5ef95903-4236-4a27-b886-9cb9944e35ac

import Mathlib
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model
import Theorems.hex_10.hex_84.Thm_WeilConjectures_Etale_generatorTrace_etale_isIso_iff_family
import Theorems.hex_5a.hex_0f.Thm_WeilConjectures_Etale_modelTraceLevels_isIso_of_relativeChartAt
import Theorems.hex_ba.hex_7a.Thm_WeilConjectures_Etale_relativeChartAt_indep

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_isIso_of_fibre`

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

set_option maxHeartbeats 500000 in
/-- The generator trace is an isomorphism on a fibre whose relative chart trace is -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {W : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι)
    {Xs : Scheme.{0}} [TopologicalSpace.NoetherianSpace Xs] [IsAffine Xs] (g : Xs ⟶ W) [Etale g] [LocallyQuasiFinite g]
    (us : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat us] [LocallyOfFinitePresentation us]
    [LocallyQuasiFinite us] {fs : Xs ⟶ Spec (.of K)} [SmoothOfRelativeDimension d fs]
    (aus : Model us) [IsFinite aus.p] (haus : LocallyProjective K aus.p)
    (Cs : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))))
    (hCs : LocallyProjective K Cs.p) (cs : Model fs) (hcs : LocallyProjective K cs.p)
    (hus : us ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs)
    (hiso : ∀ ν, IsIso ((relativeChartAt ℓ hℓ K d us aus haus Cs hCs hus cs hcs).app ν))
    (hfs : fs = g ≫ ι ≫ j ≫ p) (ν : ℕ) : IsIso (tr (g ≫ ι) ν) := by
  haveI := D.flat; haveI := D.lofp; haveI := D.lqf; haveI := D.fin; haveI := D.noeth
  subst hfs
  haveI : SmoothOfRelativeDimension d (ι ≫ j ≫ p) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (ι ≫ j ≫ p))
  haveI : Smooth (g ≫ ι ≫ j ≫ p) := SmoothOfRelativeDimension.smooth d _
  haveI : IsReduced Xs := isReduced_of_smooth_of_field (g ≫ ι ≫ j ≫ p)
  haveI : IsSeparated (g ≫ ι ≫ j ≫ p) := inferInstance
  haveI : IsSeparated g := IsSeparated.of_comp g (ι ≫ j ≫ p)
  haveI : IsSeparated ((g ≫ D.u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) :=
    inferInstance
  haveI : IsSeparated (g ≫ D.u) :=
    IsSeparated.of_comp (g ≫ D.u) (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))))
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨m, hm, hmp⟩ := exists_finite_locallyProjective_model K (ι ≫ j ≫ p) g
  haveI : IsFinite m.p := hm
  obtain ⟨a'', ha'', ha''p⟩ := exists_finite_locallyProjective_model K
    (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) (g ≫ D.u)
  haveI : IsFinite a''.p := ha''

  haveI iF : @Flat Xs (Spec (.of (MvPolynomial (Fin d) K))) (g ≫ D.u) := inferInstance
  haveI iL : @LocallyOfFinitePresentation Xs (Spec (.of (MvPolynomial (Fin d) K))) (g ≫ D.u) := inferInstance
  haveI iQ : @LocallyQuasiFinite Xs (Spec (.of (MvPolynomial (Fin d) K))) (g ≫ D.u) := inferInstance
  have hgu : (g ≫ D.u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) =
      g ≫ ι ≫ j ≫ p := by rw [Category.assoc, D.hu]
  have hind := relativeChartAt_indep ℓ hℓ K d us (g ≫ D.u) hus hgu aus haus a'' ha''p Cs
    (relativePolynomialModel K K d) hCs (relativePolynomialModel_locallyProjective K K d) cs hcs
  have hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ j ≫ p).base ⁻¹' {s}) ≤ d := fun s =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (ι ≫ j ≫ p) d s

  have E : ∀ {D : Type _} [Category D] {F G : ℕ ⥤ D} (R R' : F ⟶ G) (n : ℕ),
      R = R' → IsIso (R'.app n) → IsIso (R.app n) := by
    rintro D _ F G R R' n rfl h
    exact h
  refine (generatorTrace_etale_isIso_iff_family ℓ hℓ d j p hp tr htrans hchart ι D hdf g m hmp cs hcs
    a'' ha''p ν).mpr (modelTraceLevels_isIso_of_relativeChartAt ℓ hℓ d cs hcs (g ≫ D.u) hgu a'' ha''p ν ?_)
  exact E _ _ ν hind.symm (hiso ν)

end WeilConjectures.Etale
end

end
