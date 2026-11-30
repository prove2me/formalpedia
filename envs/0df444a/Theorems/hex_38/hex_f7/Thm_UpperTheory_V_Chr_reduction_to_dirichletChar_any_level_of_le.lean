-- Prove2me | Theorems.hex_38.hex_f7.Thm_UpperTheory_V_Chr_reduction_to_dirichletChar_any_level_of_le
-- name    : UpperTheory.V.Chr.reduction_to_dirichletChar_any_level_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:03:35.776826+00:00
-- url     : https://prove2.me/theorems/38f7d6e9-b25c-581c-ad28-042e00f426a5
-- title:
--   Chr: reduction to dirichlet Char any level of le
-- statement:
--   The Chr construction uses the reduction to dirichlet Char any level of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/ReductionToDirichletCharAnyLevelOfLe.lean#L79-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/ReductionToDirichletCharAnyLevelOfLe.lean#L79-L100

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_42.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_AbLevel
import Definitions.hex_bb.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LayerLevel
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_5d.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_EigV
import Definitions.hex_6c.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PartModel
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SignLe
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_VLe
import Definitions.hex_b6.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RelIndexInfDvd
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactLeLog
import Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
import Definitions.hex_59.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaAbsTop
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactorGS
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_3b.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_layerex
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_78.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ReductionToDirichletCharAnyLevelOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
open UpperTheory UpperTheory.V UpperTheory.V.Chr
variable (E : Type) [Field E] [NumberField E] [IsCMField E] {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ}
  {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {Ω' : Type} [Field Ω'] [Algebra E Ω'] [IsAlgClosure E Ω'] (D : LData E Ω' l)
  (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]

theorem UpperTheory.V.Chr.reduction_to_dirichletChar_any_level_of_le (hE : HasLevel E N H) [HasEnoughRootsOfUnity O (Monoid.exponent ((ZMod N)ˣ ⧸ H))] (h2 : l ≠ 2)
    {e : ℕ} (he : e ≠ 0) (T : Finset (DirichletCharacter O N)) {N' : ℕ} (hN : N' ≠ 0) :
    (↑T = evenSet O H e → plusLen D e * eO l O ≤ ∑ χ ∈ T, (V' l N' e (dirG ℚ Ω χ) +
      ((loss l N (Module.finrank ℚ E) e + N'.primeFactors.card * (Module.finrank ℚ E).factorization l : ℕ) : ℕ∞) * eO l O)) ∧
    (↑T = evenSet O H (e + 1) → minusLen D e * eO l O ≤ ∑ χ ∈ T, (V' l N' e (dirG ℚ Ω χ) +
      ((loss l N (Module.finrank ℚ E) e + N'.primeFactors.card * (Module.finrank ℚ E).factorization l : ℕ) : ℕ∞) * eO l O)) := by sorry
