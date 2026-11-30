-- Prove2me | Theorems.hex_09.hex_3c.Thm_GlobalTheory_Mem_ValAlg_ordF_of_span
-- name    : GlobalTheory.Mem.ValAlg.ordF_of_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:33.421939+00:00
-- url     : https://prove2.me/theorems/093cddd4-9933-58ca-90b9-c2f2e712baf2
-- title:
--   Val Alg: ord F of span
-- statement:
--   The Val Alg construction uses the ord F of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L19-L36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.ValAlg.ordF_of_span (v v' w : HeightOneSpectrum (𝓞 L)) (j : ℕ) (a : 𝓞 L) (ha : a ≠ 0)
    (h : Ideal.span {a} = v.asIdeal * v'.asIdeal ^ j) :
    ordF w (uOf a ha) = (if v = w then 1 else 0) + (if v' = w then (j : ℤ) else 0) := by sorry
