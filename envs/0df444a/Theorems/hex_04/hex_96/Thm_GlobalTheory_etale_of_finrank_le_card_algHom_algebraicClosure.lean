-- Prove2me | Theorems.hex_04.hex_96.Thm_GlobalTheory_etale_of_finrank_le_card_algHom_algebraicClosure
-- name    : GlobalTheory.etale_of_finrank_le_card_algHom_algebraicClosure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:53:22.370704+00:00
-- url     : https://prove2.me/theorems/04964689-7894-5e58-8a0f-5bbf10652718
-- title:
--   Global Theory: etale of finrank le card alg Hom algebraic Closure
-- statement:
--   The Global Theory construction uses the etale of finrank le card alg Hom algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFinrankLeCardAlgHomAlgebraicClosure.lean#L12-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFinrankLeCardAlgHomAlgebraicClosure.lean#L12-L59

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_53.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFinrankLeCardAlgHomAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.etale_of_finrank_le_card_algHom_algebraicClosure : ∀ (E R : Type) [Field E] [CommRing R] [Algebra E R] [Module.Finite E R], Finite (R →ₐ[E] AlgebraicClosure E) ∧ Nat.card (R →ₐ[E] AlgebraicClosure E) ≤ Module.finrank E R ∧ (Module.finrank E R ≤ Nat.card (R →ₐ[E] AlgebraicClosure E) → Algebra.Etale E R) := by sorry
