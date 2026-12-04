-- Prove2me | Theorems.hex_2c.hex_df.Thm_GlobalTheory_WeylMinorDual_mem_localization_span_iff
-- name    : GlobalTheory.WeylMinorDual.mem_localization_span_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:11.303135+00:00
-- url     : https://prove2.me/theorems/2cdfbf6c-4f45-5ad2-9608-3fbef8133503
-- title:
--   Weyl Minor Dual: mem localization span iff
-- statement:
--   The Weyl Minor Dual construction uses the mem localization span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L257-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L257-L287

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility

theorem GlobalTheory.WeylMinorDual.mem_localization_span_iff {R K V κ κ' : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V] [Fintype κ] [DecidableEq κ] (p : Ideal R) [p.IsPrime]
    (B : V →ₗ[K] V →ₗ[K] K) (D E : κ → V) (h : ∀ i j, B (D i) (E j) = if i = j then 1 else 0)
    (G : κ' → V) (hG : Submodule.span R (Set.range G) = Submodule.span R (Set.range E))
    (x : V) (hx : x ∈ Submodule.span K (Set.range D)) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ p (Submodule.span R (Set.range D)) ↔
      ∀ j, B x (G j) ∈ Formalism.HermitianLatticesTheory.localization₂ p (1 : Submodule R K) := by sorry
