-- Prove2me | Theorems.hex_07.hex_4c.Thm_P2M_UpperTheory_V_Z_Win_A4_safeUGap__dc19ab6802b8
-- name    : P2M_UpperTheory_V_Z_Win_A4_safeUGap__dc19ab6802b8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:14:27.968541+00:00
-- url     : https://prove2.me/theorems/074cc370-f0a1-5fcf-8c2c-8f82a96e07df
-- title:
--   P2 M Upper Theory V Z Win A4 safe UGap  dc19ab6802b8: P2 M Upper Theory V Z Win A4 safe UGap  dc19ab6802b8
-- statement:
--   The P2 M Upper Theory V Z Win A4 safe UGap  dc19ab6802b8 construction uses the P2 M Upper Theory V Z Win A4 safe UGap  dc19ab6802b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlAllOf.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlAllOf.lean#L28-L28

import Definitions.hex_b8.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_TeichNotLt
import Definitions.hex_8e.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_FlagLaws
import Definitions.hex_a1.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlOfOne
import Definitions.hex_39.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_SplitIrr
import Definitions.hex_1d.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_PotQOf
import Definitions.hex_20.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.A4
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {n : ℕ}
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {M : ℕ} {m : Fin n → ℤ} {r : G F Ω →* GL (Fin n) (Qbar l)}

theorem P2M_UpperTheory_V_Z_Win_A4_safeUGap__dc19ab6802b8 (_ : Level l M m r) (h : ∀ i j, m i ≠ m j + 1) : SafeRA l M m r := by sorry

alias «UpperTheory».«V».«Z».«Win».«A4».«safeUGap'» := P2M_UpperTheory_V_Z_Win_A4_safeUGap__dc19ab6802b8
