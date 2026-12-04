-- Prove2me | Theorems.hex_3a.hex_68.Thm_GlobalTheory_PlaneBasis_smul_mem_int
-- name    : GlobalTheory.PlaneBasis.smul_mem_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:26.628589+00:00
-- url     : https://prove2.me/theorems/3a685df5-b97a-5722-b8b0-c0205fdc931f
-- title:
--   Plane Basis: smul mem int
-- statement:
--   The Plane Basis construction uses the smul mem int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L31-L33

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.PlaneBasis.smul_mem_int {S : Submodule (v.adicCompletionIntegers F) (Fin n → v.adicCompletion F)}
    {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F) {u : Fin n → v.adicCompletion F}
    (hu : u ∈ S) : a • u ∈ S := by sorry
