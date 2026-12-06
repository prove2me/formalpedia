-- Prove2me | Theorems.hex_2d.hex_0b.Thm_UpperTheory_V_Af_CuspFin_polySlices
-- name    : UpperTheory.V.Af.CuspFin.polySlices
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:05:47.23687+00:00
-- url     : https://prove2.me/theorems/2d0bbaa7-a05d-5541-8b04-781e7a0419d7
-- title:
--   Cusp Fin: poly Slices
-- statement:
--   The Cusp Fin construction uses the poly Slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L97-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L97-L131

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_d6.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_TypePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin

theorem UpperTheory.V.Af.CuspFin.polySlices : ∀ (T M ι : Type) [AddCommGroup T] [Module ℂ T] [AddCommGroup M] [Module ℂ M] (C : Module.End ℂ T) (D : Module.End ℂ M) (s : ι → T →ₗ[ℂ] M), (∀ i x, D (s i x) = s i (C x)) → ∀ (V : Submodule ℂ M), FiniteDimensional ℂ V → ∀ N : Submodule ℂ T, (∀ x ∈ N, C x ∈ N) → (∀ i, ∀ x ∈ N, s i x ∈ V) → ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧ ∀ i, ∀ x ∈ N, s i (Polynomial.aeval C q x) = 0 := by sorry
