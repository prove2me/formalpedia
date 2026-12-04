-- Prove2me | Theorems.hex_06.hex_e3.Thm_UpperTheory_V_FieldIso_isRegAlg_pullSub
-- name    : UpperTheory.V.FieldIso.isRegAlg_pullSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:20:26.15005+00:00
-- url     : https://prove2.me/theorems/06e33b35-16d2-514c-b6b4-5d6ac27df1f3
-- title:
--   Field Iso: is Reg Alg pull Sub
-- statement:
--   The Field Iso construction uses the is Reg Alg pull Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L398-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L398-L411

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)

theorem UpperTheory.V.FieldIso.isRegAlg_pullSub {π : CuspSub F a} (h : (CG.mk π).IsRegAlg) : (CG.mk (pullSub j π)).IsRegAlg := by sorry
