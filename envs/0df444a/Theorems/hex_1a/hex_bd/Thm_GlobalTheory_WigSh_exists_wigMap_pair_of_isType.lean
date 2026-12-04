-- Prove2me | Theorems.hex_1a.hex_bd.Thm_GlobalTheory_WigSh_exists_wigMap_pair_of_isType
-- name    : GlobalTheory.WigSh.exists_wigMap_pair_of_isType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:55.456063+00:00
-- url     : https://prove2.me/theorems/1abdc7d0-47a6-5343-8d87-afced5b15c06
-- title:
--   Wig Sh: exists wig Map pair of is Type
-- statement:
--   The Wig Sh construction uses the exists wig Map pair of is Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointCompIsometryEquiv.lean#L23-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointCompIsometryEquiv.lean#L23-L49

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_11.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBoundStatement
import Definitions.hex_1d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfIsTypeOfParamEq
import Definitions.hex_7e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapComp
import Definitions.hex_c9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapZeroOfContraction
import Definitions.hex_da.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointCompIsometryEquiv
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory GlobalTheory.WigSh

theorem GlobalTheory.WigSh.exists_wigMap_pair_of_isType : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp] (Vm : Type) [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm] [FiniteDimensional ℂ Vm] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : Mx k r → (V →L[ℂ] V)) (πp : Mx k r → (Vp →L[ℂ] Vp)) (πm : Mx k r → (Vm →L[ℂ] Vm)) (u up um : ℕ → ℝ) (l n₀ : ℕ) (b : ℝ), inWb k r z → 0 < Tz k r z → IsType k r z π u → (∀ i ∈ Finset.Icc 1 (k - 1), ∃ N : ℕ, u i - u (i + 1) = (N : ℝ) + 1) → 1 ≤ l → l < k → 2 * (n₀ : ℝ) + 1 ≤ u l - u (l + 1) → (∀ i ∈ Finset.Icc 1 k, |u i| ≤ b) → (n₀ : ℝ) ≤ b → 1 ≤ b → IsType k r z πp up → IsType k r z πm um → (∀ i ∈ Finset.Icc 1 k, up i = if i = l + 1 then u i + (n₀ : ℝ) else u i) → (∀ i ∈ Finset.Icc 1 k, um i = if i = l then u i - (n₀ : ℝ) else u i) → ∃ (Ap : (Fin (2 * r + k + 1) → ℂ) → (Vp →L[ℂ] V)) (Am : (Fin (2 * r + k + 1) → ℂ) → (Vm →L[ℂ] V)), GlobalTheory.WigSh.WigMap k r z πp π n₀ Ap ∧ GlobalTheory.WigSh.WigMap k r z πm π n₀ Am ∧ ∀ ω, inWb k r ω → herm (Hpk k r) ω z = 0 → ∀ v : V, (herm (Hpk k r) ω ω).re ^ n₀ * ‖v‖ ^ 2 ≤ (3 * b) ^ (2 * n₀) * (‖ContinuousLinearMap.adjoint (Ap ω) v‖ ^ 2 + ‖ContinuousLinearMap.adjoint (Am ω) v‖ ^ 2) := by sorry
