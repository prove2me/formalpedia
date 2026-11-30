-- Prove2me | Theorems.hex_12.hex_29.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_loc
-- name    : GlobalTheory.Mem.Chr.AntiExist.conj_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:56:31.692486+00:00
-- url     : https://prove2.me/theorems/12294b32-d832-591d-9b4b-8d58d8dbf03c
-- title:
--   Anti Exist: conj loc
-- statement:
--   The Anti Exist construction uses the conj loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHeckeCharTrivOnRealSubfieldInfinityType.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHeckeCharTrivOnRealSubfieldInfinityType.lean#L83-L91

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameLocOfResidue
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_ad.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfRoot
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.AntiExist
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.AntiExist.conj_loc {c : L ≃+* L} {C : Ideles L →* Ideles L} (hC : IsConjI c C) {v v' : HeightOneSpectrum (𝓞 L)}
    (h : ConjPl c v v') (x : (v.adicCompletion L)ˣ) :
    ∃ x' : (v'.adicCompletion L)ˣ, C (localIdele L v x) = localIdele L v' x' ∧
      Valued.v (x' : v'.adicCompletion L) = Valued.v (x : v.adicCompletion L) ∧
      Valued.v ((x' : v'.adicCompletion L) - 1) = Valued.v ((x : v.adicCompletion L) - 1) := by sorry
