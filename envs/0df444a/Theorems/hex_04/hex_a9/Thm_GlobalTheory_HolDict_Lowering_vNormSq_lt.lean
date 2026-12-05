-- Prove2me | Theorems.hex_04.hex_a9.Thm_GlobalTheory_HolDict_Lowering_vNormSq_lt
-- name    : GlobalTheory.HolDict.Lowering.vNormSq_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:15:52.755118+00:00
-- url     : https://prove2.me/theorems/04a91b76-d021-56e0-9c75-ba7f85f677b8
-- title:
--   Lowering: v Norm Sq lt
-- statement:
--   The Lowering construction uses the v Norm Sq lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKtypeHolomorphicKilledByLoweringRoots.lean#L57-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKtypeHolomorphicKilledByLoweringRoots.lean#L57-L143

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}

theorem GlobalTheory.HolDict.Lowering.vNormSq_lt (p : ℕ) (ε : Fin n → Bool) (hε : ∀ a, ε a = decide ((a : ℕ) < p)) (Λ μ : Fin n → ℝ)
    (hΛ : ∀ i j, i < j → ε i = ε j → Λ j ≤ Λ i) (hμ : ∀ i j, i < j → ε i = ε j → μ j ≤ μ i)
    (hV : ∀ a c : Fin n, ε a = true → ε c = false → vNormSq ε (Λ - root a c) < vNormSq ε Λ)
    (a c : Fin n) (ha : ε a = true) (hc : ε c = false) (hd : CDom ε (μ + root a c) Λ) :
    vNormSq ε μ < vNormSq ε Λ := by sorry
