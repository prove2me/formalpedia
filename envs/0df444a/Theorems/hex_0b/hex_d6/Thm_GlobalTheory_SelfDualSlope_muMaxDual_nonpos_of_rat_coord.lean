-- Prove2me | Theorems.hex_0b.hex_d6.Thm_GlobalTheory_SelfDualSlope_muMaxDual_nonpos_of_rat_coord
-- name    : GlobalTheory.SelfDualSlope.muMaxDual_nonpos_of_rat_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:04.603673+00:00
-- url     : https://prove2.me/theorems/0bd62dff-7832-5e7f-aca5-9b99941d6f41
-- title:
--   Self Dual Slope: mu Max Dual nonpos of rat coord
-- statement:
--   The Self Dual Slope construction uses the mu Max Dual nonpos of rat coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeMajorant.lean#L15-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeMajorant.lean#L15-L63

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlopeStatement
import Definitions.hex_ed.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.SelfDualSlope
open Formalism.L2.GlobalTheoryTheory.HLatOps

theorem GlobalTheory.SelfDualSlope.muMaxDual_nonpos_of_rat_coord : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K), IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 → ∀ (A : HLat K) (n : ℕ) (H : Matrix (Fin n) (Fin n) K) (e : (Fin n → K) ≃ₗ[K] A.V) (M : Submodule (𝓞 K) (Fin n → K)), A.Good → 0 < A.rank → (∀ i j, H i j ∈ K0) → (∀ (v : InfinitePlace K) (i j : Fin n), Formalism.HermitianLatticesTheory.majAt A.b A.X v (e (Pi.single i 1)) (e (Pi.single j 1)) = v.embedding (H i j)) → A.L = M.map (e.toLinearMap.restrictScalars (𝓞 K)) → Formalism.HermitianLatticesTheory.dual (hform H) M ≤ M → A.muMaxDual ≤ 0 := by sorry
