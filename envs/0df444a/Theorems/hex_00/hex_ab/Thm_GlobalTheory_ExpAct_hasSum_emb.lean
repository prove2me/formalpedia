-- Prove2me | Theorems.hex_00.hex_ab.Thm_GlobalTheory_ExpAct_hasSum_emb
-- name    : GlobalTheory.ExpAct.hasSum_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:36:35.504015+00:00
-- url     : https://prove2.me/theorems/00ab8794-cc64-503b-a969-31b70e41555b
-- title:
--   Exp Act: has Sum emb
-- statement:
--   The Exp Act construction uses the has Sum emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakExponentialActionOnFockVectors.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakExponentialActionOnFockVectors.lean#L114-L119

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ExpAct
open Matrix NumberField IsDedekindDomain
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] (L : Module.End ℂ V) (N : Submodule ℂ V) [FiniteDimensional ℂ N]
  (hN : ∀ y ∈ N, L y ∈ N)

theorem GlobalTheory.ExpAct.hasSum_emb (v : V) (hv : v ∈ N) (l : V →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * l ((L ^ n) v))
      (l (emb N (NormedSpace.exp (mat L N hN) *ᵥ crd N ⟨v, hv⟩))) := by sorry
