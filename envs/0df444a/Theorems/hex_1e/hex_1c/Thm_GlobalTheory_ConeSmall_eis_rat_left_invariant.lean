-- Prove2me | Theorems.hex_1e.hex_1c.Thm_GlobalTheory_ConeSmall_eis_rat_left_invariant
-- name    : GlobalTheory.ConeSmall.eis_rat_left_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:00:38.97187+00:00
-- url     : https://prove2.me/theorems/1e1ce752-32ab-5e19-b8b6-64f03917a901
-- title:
--   Cone Small: eis rat left invariant
-- statement:
--   The Cone Small construction uses the eis rat left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesRationalInvariant.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesRationalInvariant.lean#L17-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmall

theorem GlobalTheory.ConeSmall.eis_rat_left_invariant : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (K : Subgroup (UA σ J)) (x : Fin n → E) (Eis : ℂ → UA σ J → ℂ),
    GlobalTheory.ConeSmall.IsEisSer K x Eis → ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ γ ∈ ratU σ J, ∀ g, Eis s (γ * g) = Eis s g := by sorry
