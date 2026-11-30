-- Prove2me | Theorems.hex_00.hex_aa.Thm_GlobalTheory_Mem_DetClass_exists_nat_valued_lt_finset
-- name    : GlobalTheory.Mem.DetClass.exists_nat_valued_lt_finset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:57:06.028227+00:00
-- url     : https://prove2.me/theorems/00aaa7c9-ac80-5398-b4b7-84d04eb5a579
-- title:
--   Det Class: exists nat valued lt finset
-- statement:
--   The Det Class construction uses the exists nat valued lt finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L133-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L133-L146

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.DetClass.exists_nat_valued_lt_finset (T : Finset (HeightOneSpectrum (𝓞 L)))
    (γ : HeightOneSpectrum (𝓞 L) → WithZero (Multiplicative ℤ)) (hγ : ∀ P, γ P ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ P ∈ T, Valued.v (N : P.adicCompletion L) < γ P := by sorry
