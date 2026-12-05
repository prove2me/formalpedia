-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.awayLcc_of_constructible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:36:22.275385+00:00
-- url     : https://prove2.me/submissions/ea9524ab-f1a0-40a1-b255-cb6d47795719

import Mathlib
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Theorems.hex_9c.hex_4a.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_of_shortExact
import Theorems.hex_60.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek_of_isDomain
import Theorems.hex_27.hex_b8.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_off_finiteEtale_radicial

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.awayLcc_of_constructible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in

/-- Generic constancy of the higher direct images of the projective line -/
theorem _root_.solution (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)}
    (hF : IsConstructibleTorsion F) (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0) :
    AwayLcc F := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨a, ha, B, _, _, _, _, hE, Z, i, _, h1, h2, hlcc⟩ :=
    exists_away_lcc_off_finiteEtale_radicial hF
  let Aa := Localization.Away a
  have : IsDomain Aa :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hinj : Function.Injective (algebraMap A Aa) :=
    IsLocalization.injective Aa (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  rw [← ringExpChar_eq_of_injective _ hinj] at hE
  have : Module.Finite Aa B := hE.1
  letI : Algebra K B := ((algebraMap Aa B).comp (algebraMap K Aa)).toAlgebra
  have : IsScalarTower K Aa B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType K Aa := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A Aa)
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K Aa) (inferInstance : Algebra.FiniteType Aa B)
  have : IsFinite (i ≫ P1.π B) := h1
  have : AlgebraicGeometry.Etale (i ≫ P1.π B) := h2
  have hn' : IsUnit (n : B) := by simpa using (hn.map (algebraMap A Aa)).map (algebraMap Aa B)

  let G := (smallEtalePullback (P1.bcMap Aa B ≫ P1.bcMap A Aa)).obj F
  have hG : IsConstructibleTorsion G := isConstructibleTorsion_pullback _ hF
  have hnG : n • 𝟙 G = 0 := P1Vanish.nsmul_id_pullback _ hnF

  let L := (smallEtalePullback (jCompl i)).obj G
  have hnL : n • 𝟙 L = 0 := P1Vanish.nsmul_id_pullback _ hnG
  have k₁ : AwayLcc (excisionComplex i G).X₁ :=
    awayLcc_iso ((shriek (jCompl i)).mapIso ((restrIsoPullback (jCompl i)).app G).symm)
      (awayLcc_shriek_of_isDomain hNF hRS K i n hn' L hlcc hnL)
  have k₃ : AwayLcc (excisionComplex i G).X₃ :=
    awayLcc_pushforward K i (isConstructibleTorsion_pullback _ hG)
  have kG : AwayLcc G := awayLcc_of_shortExact (excision_shortExact i G) k₁ k₃

  have kG' : AwayLcc ((smallEtalePullback (P1.bcMap Aa B)).obj
      ((smallEtalePullback (P1.bcMap A Aa)).obj F)) :=
    awayLcc_iso ((smallEtalePullbackComp _ _).app F) kG
  exact awayLcc_of_awayLcc_bc_away ha F (awayLcc_of_awayLcc_bc_radicial hE _ kG')

end WeilConjectures.TraceFormula.Finiteness
end

end
