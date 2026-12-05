-- Prove2me | Theorems.hex_2d.hex_5c.Thm_GlobalTheory_LevRead_eq_pow_mul_of_norm_one
-- name    : GlobalTheory.LevRead.eq_pow_mul_of_norm_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:05.663493+00:00
-- url     : https://prove2.me/theorems/2d5cf771-4092-55a6-b6b6-be768e3da138
-- title:
--   Lev Read: eq pow mul of norm one
-- statement:
--   The Lev Read construction uses the eq pow mul of norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L89-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L89-L120

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevRead

theorem GlobalTheory.LevRead.eq_pow_mul_of_norm_one {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} (U : Set V)
    (hU : IsOpen U) (hc : IsPreconnected U) (m : ι → ℕ) (P₂ P : ι → V → ℂ) (g : V → ℂ)
    (hP₂ : ∀ i, DifferentiableOn ℂ (P₂ i) U) (hP : ∀ i, DifferentiableOn ℂ (P i) U) (hg1 : ∀ x ∈ U, ‖g x‖ = 1)
    (hg : ∀ i, ∀ x ∈ U, P₂ i x = g x ^ m i * P i x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ∀ x ∈ U, P₂ i x = u ^ m i * P i x := by sorry
