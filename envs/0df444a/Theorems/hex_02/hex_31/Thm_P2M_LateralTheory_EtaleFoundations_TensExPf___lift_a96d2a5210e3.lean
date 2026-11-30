-- Prove2me | Theorems.hex_02.hex_31.Thm_P2M_LateralTheory_EtaleFoundations_TensExPf___lift_a96d2a5210e3
-- name    : P2M_LateralTheory_EtaleFoundations_TensExPf___lift_a96d2a5210e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:47.014173+00:00
-- url     : https://prove2.me/theorems/02317584-ac34-4528-b502-6f5c37736dcc
-- title:
--   P2 M Lateral Theory Etale Foundations Tens Ex Pf   lift a96d2a5210e3: P2 M Lateral Theory Etale Foundations Tens Ex Pf   lift a96d2a5210e3
-- statement:
--   The P2 M Lateral Theory Etale Foundations Tens Ex Pf   lift a96d2a5210e3 construction uses the P2 M Lateral Theory Etale Foundations Tens Ex Pf   lift a96d2a5210e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L49-L56

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_04.hex_18.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationTensorExistsOfComple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensExPf
open LateralTheory.EtaleFoundations.TwMulPf
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_TensExPf___lift_a96d2a5210e3 {A B : Shv R} {K : Cx R} (τ : Pair (sgl A) (sgl B) K) (U : Scheme.{0}) (w : ℤ)
    (x : Tens (sgl A) (sgl B) U w) : (μ τ).lift U w x = Sec.map (e K w) (τ.lift U w x) := by sorry

alias «LateralTheory».«EtaleFoundations».«TensExPf».«μ_lift» := P2M_LateralTheory_EtaleFoundations_TensExPf___lift_a96d2a5210e3
