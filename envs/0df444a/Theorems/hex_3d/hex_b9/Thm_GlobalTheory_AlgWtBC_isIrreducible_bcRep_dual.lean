-- Prove2me | Theorems.hex_3d.hex_b9.Thm_GlobalTheory_AlgWtBC_isIrreducible_bcRep_dual
-- name    : GlobalTheory.AlgWtBC.isIrreducible_bcRep_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:47.303194+00:00
-- url     : https://prove2.me/theorems/3db940ea-6adf-5b62-86fc-8d5e678082ea
-- title:
--   Alg Wt BC: is Irreducible bc Rep dual
-- statement:
--   The Alg Wt BC construction uses the is Irreducible bc Rep dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L36-L43

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
import Definitions.hex_cf.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientIsIrreducibleFiniteDimensionalStatement
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducibleStatement
import Definitions.hex_37.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgWtBC
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {G : Type} [Group G]
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.AlgWtBC.isIrreducible_bcRep_dual (ρ : Representation K G V)
    (h : (bcRep (K' := K') ρ).dual.IsIrreducible) : (bcRep (K' := K') ρ.dual).IsIrreducible := by sorry
