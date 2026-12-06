-- Prove2me | Theorems.hex_04.hex_31.Thm_UpperTheory_V_Hi_JEx_red_eq
-- name    : UpperTheory.V.Hi.JEx.red_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:16:01.76851+00:00
-- url     : https://prove2.me/theorems/04310892-1a9c-5362-bccc-bb6f6c79514f
-- title:
--   JEx: red eq
-- statement:
--   The JEx construction uses the red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/HeckePolCoeff.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/HeckePolCoeff.lean#L78-L91

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_8d.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_KerTest
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_KillsLam
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_OElRep
import Definitions.hex_93.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_FormRep
import Definitions.hex_b8.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarInj
import Definitions.hex_7d.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarIffLam
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
import Definitions.hex_0e.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ExtDense
import Definitions.hex_6d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepCont
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Mathlib.RingTheory.Teichmuller
import Definitions.hex_27.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HeckePolMap
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_8e.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_HeckePolCoeff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.AlgebraTools.Det
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx

theorem UpperTheory.V.Hi.JEx.red_eq {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
    (r : Resid F O n) {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (D : GDet n R F.G₀) (hD : D.IsCont (maximalIdeal R))
    (S : Set F.G₀) (hS : Dense S)
    (h : ∀ g ∈ S, (D.chi (MonoidAlgebra.single g 1)).map (res O R : R →+* ResidueField O) = r.Dbar.chi (MonoidAlgebra.single g 1)) :
    D.map (res O R : R →+* ResidueField O) = r.Dbar := by sorry
