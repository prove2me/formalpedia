-- Prove2me | Theorems.hex_01.hex_a3.Thm_GlobalTheory_FinPartHeis_finPart
-- name    : GlobalTheory.FinPartHeis.finPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:14:54.840685+00:00
-- url     : https://prove2.me/theorems/01a3e471-e7c4-5b74-9671-85a8d1d8e04f
-- title:
--   Fin Part Heis: fin Part
-- statement:
--   The Fin Part Heis construction uses the fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSchwartzSetIntegralShift.lean#L43-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSchwartzSetIntegralShift.lean#L43-L245

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_60.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsIntMulIsIntegralOfTrace_d66162b46f1d0309
import Definitions.hex_48.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchwartzSetIntegralShift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.FinPartHeis

theorem GlobalTheory.FinPartHeis.finPart : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (y : Fin d → E),
    B.IsGood σ → M.IsGood B.ψ → ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ N : ℕ, 1 ≤ N →
    ∃ S : Set (Fn F n d), S.Finite ∧ S ⊆ schA F (Fin n × Fin d) ∧ ∀ ξ : Fin n → E, (∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) →
      ∃ Φ ∈ S, M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F y)) Ψ =
        M.co.rho B.ψ (realAd F 1 • Matrix.vecMulVec (incV F ξ) (incV F y)) Φ := by sorry
