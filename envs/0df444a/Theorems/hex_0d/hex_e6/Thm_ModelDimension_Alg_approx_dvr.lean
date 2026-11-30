-- Prove2me | Theorems.hex_0d.hex_e6.Thm_ModelDimension_Alg_approx_dvr
-- name    : ModelDimension.Alg.approx_dvr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:08.110442+00:00
-- url     : https://prove2.me/theorems/0de68e41-347f-450a-b15f-a55befad722f
-- title:
--   Alg: approx dvr
-- statement:
--   The Alg construction uses the approx dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AlgebraicApproximationValued.lean#L10-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AlgebraicApproximationValued.lean#L10-L147

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
import Definitions.hex_57.hex_0a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AlgebraicApproximationValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Pj
open Polynomial IsDedekindDomain

theorem ModelDimension.Alg.approx_dvr (F : Type) [Field F] [NumberField F] (R : Type) [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.Smooth F R] (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [CharZero V] [Field K] [Algebra V K] [IsFractionRing V K]
    (hT : Finite (IsLocalRing.ResidueField V)) (io : F →+* K) (ψ : R →+* K) (hψ : ψ.comp (algebraMap F R) = io)
    (S : Finset R) (n : ℕ) (g : R) (hg : g ≠ 0) : ∃ ψ' : R →+* K, ψ'.comp (algebraMap F R) = io ∧
      (∀ x, IsAlgebraic ℤ (ψ' x)) ∧ (∀ s ∈ S, ψ' s = ψ s ∨ (n : ℤ) ≤ vV V (ψ' s - ψ s)) ∧ ψ' g ≠ 0 := by sorry
