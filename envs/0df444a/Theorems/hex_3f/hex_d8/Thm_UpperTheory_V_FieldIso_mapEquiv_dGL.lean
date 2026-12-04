-- Prove2me | Theorems.hex_3f.hex_d8.Thm_UpperTheory_V_FieldIso_mapEquiv_dGL
-- name    : UpperTheory.V.FieldIso.mapEquiv_dGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:45.438576+00:00
-- url     : https://prove2.me/theorems/3fd8731c-5d5d-5fa9-9b69-a3d00aa5fb9a
-- title:
--   Field Iso: map Equiv d GL
-- statement:
--   The Field Iso construction uses the map Equiv d GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L428-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L428-L433

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.LFun GlobalTheory.LFun.ConjPlace Formalism.UG GlobalTheory.PRep
variable {K K' : Type} [Field K] [Field K'] (c : K ≃+* K') {O : Subring K} {O' : Subring K'}
  (hO : ∀ x, c x ∈ O' ↔ x ∈ O)

theorem UpperTheory.V.FieldIso.mapEquiv_dGL (ϖ : Kˣ) (i : ℕ) :
    Units.mapEquiv c.mapMatrix.toMulEquiv (dGL a ϖ i) = dGL a (Units.map (c : K →* K') ϖ) i := by sorry
