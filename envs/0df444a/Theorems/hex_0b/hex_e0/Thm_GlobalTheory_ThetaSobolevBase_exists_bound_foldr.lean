-- Prove2me | Theorems.hex_0b.hex_e0.Thm_GlobalTheory_ThetaSobolevBase_exists_bound_foldr
-- name    : GlobalTheory.ThetaSobolevBase.exists_bound_foldr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:09.030728+00:00
-- url     : https://prove2.me/theorems/0be08c99-1a58-58f3-a162-47a7d712f474
-- title:
--   Theta Sobolev Base: exists bound foldr
-- statement:
--   The Theta Sobolev Base construction uses the exists bound foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergWordL2Bound.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergWordL2Bound.lean#L16-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaSobolevBase
open scoped Classical SchwartzMap ENNReal

theorem GlobalTheory.ThetaSobolevBase.exists_bound_foldr {M U : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : U →ₗ[ℝ] M →ₗ[ℝ] M) (m : M) (ℓ : ℕ) :
    ∀ T : M →ₗ[ℝ] E, ∃ B : ℝ, ∀ l : List U, l.length ≤ ℓ → (∀ u ∈ l, ‖u‖ ≤ 1) →
      ‖T (l.foldr (fun u x => D u x) m)‖ ≤ B := by sorry
