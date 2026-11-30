-- Prove2me | Theorems.hex_2a.hex_03.Thm_GlobalTheory_EtC_TensUniv_map_d
-- name    : GlobalTheory.EtC.TensUniv.map_d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:59.353527+00:00
-- url     : https://prove2.me/theorems/2a030bfa-b9c3-594a-a539-feea4cbe45fe
-- title:
--   Tens Univ: map d
-- statement:
--   The Tens Univ construction uses the map d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L146-L148

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.TensUniv.map_d {I I' : Cx R} (f : I ⟶ I') (s : ℤ) {U : Scheme.{0}} (a : Sec (I.X s) U) :
    Sec.map (f.f (s + 1)) (Sec.map (I.d s (s + 1)) a) = Sec.map (I'.d s (s + 1)) (Sec.map (f.f s) a) := by sorry
