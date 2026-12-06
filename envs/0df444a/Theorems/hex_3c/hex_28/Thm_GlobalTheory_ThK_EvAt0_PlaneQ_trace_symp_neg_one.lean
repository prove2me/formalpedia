-- Prove2me | Theorems.hex_3c.hex_28.Thm_GlobalTheory_ThK_EvAt0_PlaneQ_trace_symp_neg_one
-- name    : GlobalTheory.ThK.EvAt0.PlaneQ.trace_symp_neg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:07:07.507348+00:00
-- url     : https://prove2.me/theorems/3c287ea2-6928-5d02-835b-40ea721ec178
-- title:
--   Plane Q: trace symp neg one
-- statement:
--   The Plane Q construction uses the trace symp neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSympNegOne.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSympNegOne.lean#L14-L27

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationGauss
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_e1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSympNegOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.PlaneQ

theorem GlobalTheory.ThK.EvAt0.PlaneQ.trace_symp_neg_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (τ : ∀ w : InfinitePlace F, EmbOver E w) (n d : ℕ) (JX : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E)
      (u v : Matrix (Fin n) (Fin d) (AE F E)),
      Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW) u v)) =
        ∑ w, -2 * (∑ i, ∑ j, ∑ k, ∑ l, piInf (τ w) (u i j) * (τ w).1 (JX i k) * (τ w).1 (JW j l) *
          star (piInf (τ w) (v k l))).re := by sorry
