-- Prove2me | Theorems.hex_3f.hex_2c.Thm_GlobalTheory_Mem_UnitOpen_isOpen_val_le
-- name    : GlobalTheory.Mem.UnitOpen.isOpen_val_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:08:47.973743+00:00
-- url     : https://prove2.me/theorems/3f2c4c1c-050e-4f85-9f04-8fe36ce015a2
-- title:
--   Unit Open: is Open val le
-- statement:
--   The Unit Open construction uses the is Open val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitOpenAndCongrOpen.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitOpenAndCongrOpen.lean#L12-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnitOpen
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.UnitOpen.isOpen_val_le (v : HeightOneSpectrum (𝓞 L)) (m : ℤ) :
    IsOpen {x : v.adicCompletion L | Valued.v x ≤ WithZero.exp m} := by sorry
