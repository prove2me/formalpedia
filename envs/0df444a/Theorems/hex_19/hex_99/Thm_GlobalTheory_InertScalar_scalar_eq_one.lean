-- Prove2me | Theorems.hex_19.hex_99.Thm_GlobalTheory_InertScalar_scalar_eq_one
-- name    : GlobalTheory.InertScalar.scalar_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:44:54.985972+00:00
-- url     : https://prove2.me/theorems/1999c53e-5794-5954-a5f8-50a6aeb9e916
-- title:
--   Inert Scalar: scalar eq one
-- statement:
--   The Inert Scalar construction uses the scalar eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilVacuumScalarEqOneInertPlace.lean#L17-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilVacuumScalarEqOneInertPlace.lean#L17-L81

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledFirstFactorMemSiegelClosureStatement
import Definitions.hex_01.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement
import Definitions.hex_a2.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesIntegralUnipotentInertPlaceStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberFieldStatement
import Definitions.hex_04.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumScalarEqOneInertPlace
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertScalar

theorem GlobalTheory.InertScalar.scalar_eq_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → v ∉ X.T →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, ∀ c : ℂ, Acts (evFin F v) (om' (1, k)) (G.M'.vac v) (c • G.M'.vac v) → c = 1 := by sorry
