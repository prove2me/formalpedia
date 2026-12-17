-- Prove2me | Theorems.hex_47.hex_c2.Thm_UpperTheory_Gal_W2_Seed_Arith_datum_toG
-- name    : UpperTheory.Gal.W2.Seed.Arith.datum_toG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:29.460486+00:00
-- url     : https://prove2.me/theorems/47c21891-9db8-5260-badc-1b3125b1011a
-- title:
--   Arith: datum to G
-- statement:
--   The Arith construction uses the datum to G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/DatumToG.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/DatumToG.lean#L181-L182

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Seed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open UpperTheory.Gal.W2.Seed.Arith
variable (A : Arith E)

theorem UpperTheory.Gal.W2.Seed.Arith.datum_toG {n : ℕ} (h : A.Facts n) (q q' : ℕ) [Fact q.Prime] [Fact q'.Prime] (hs hp hs' hp') :
    (A.datum h q hs hp).toG = (A.datum h q' hs' hp').toG := by sorry
