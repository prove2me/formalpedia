-- Prove2me | Theorems.hex_3c.hex_69.Thm_GlobalTheory_T_eisenstein_series_rational_invariant
-- name    : GlobalTheory.T.eisenstein_series_rational_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:46.827129+00:00
-- url     : https://prove2.me/theorems/3c698f64-4f6e-5adb-b3e8-5f2aed71e9ff
-- title:
--   T: eisenstein series rational invariant
-- statement:
--   The T construction uses the eisenstein series rational invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesRationalInvariantStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesRationalInvariantStatement.lean#L13-L16

import Mathlib
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariantStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_series_rational_invariant : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (K : Subgroup (UA σ J)) (x : Fin n → E) (Eis : ℂ → UA σ J → ℂ),
    GlobalTheory.ConeSmall.IsEisSer K x Eis → ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ γ ∈ ratU σ J, ∀ g, Eis s (γ * g) = Eis s g := by sorry
