-- Prove2me | Theorems.hex_17.hex_b9.Thm_UpperTheory_Gal_Int_Cong_exists_locLev
-- name    : UpperTheory.Gal.Int.Cong.exists_locLev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:28.853108+00:00
-- url     : https://prove2.me/theorems/17b926aa-a1a8-5041-9d78-a2b870de639b
-- title:
--   Cong: exists loc Lev
-- statement:
--   The Cong construction uses the exists loc Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/OpenCompactMap.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/OpenCompactMap.lean#L16-L58

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelAwayAdapted
import Definitions.hex_67.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_OpenCompactMap
import Theorems.hex_27.hex_23.Thm_GlobalTheory_InertTrivial_Gen_intU
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open GlobalTheory.Cong.AdaptLev
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Int.Cong.exists_locLev {U : Submodule ℂ (UA E a → ℂ)} (hU : IsAutRepU U) (w₀ : HeightOneSpectrum (𝓞 E)) :
    ∃ H : HeightOneSpectrum (𝓞 E) → Subgroup (UA E a), (∀ w, H w ≤ intU a w) ∧
      (∀ w, IsOpen (((H w).subgroupOf (locU a w)) : Set (locU a w))) ∧ (∀ w u, ¬ Apart w u → H w = H u) ∧
      (∀ w, ∃ φ ∈ U, φ ≠ 0 ∧ ∀ x ∈ H w, RU E a x φ = φ) ∧
      (∀ w, (∃ φ ∈ U, φ ≠ 0 ∧ ∀ x ∈ intU a w, RU E a x φ = φ) → H w = intU a w) ∧
      ∀ᶠ w in Filter.cofinite, H w = intU a w := by sorry
