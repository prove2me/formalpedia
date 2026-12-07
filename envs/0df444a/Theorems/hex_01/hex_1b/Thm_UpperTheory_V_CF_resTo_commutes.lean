-- Prove2me | Theorems.hex_01.hex_1b.Thm_UpperTheory_V_CF_resTo_commutes
-- name    : UpperTheory.V.CF.resTo_commutes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:21.324487+00:00
-- url     : https://prove2.me/theorems/011bafb2-db1b-5cb6-a98c-e4810b984733
-- title:
--   CF: res To commutes
-- statement:
--   The CF construction uses the res To commutes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/IsClassFieldHilbert.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/IsClassFieldHilbert.lean#L33-L34

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.CF
variable (k K H : Type) [Field k] [Field K] [Field H] [Algebra k K] [Algebra K H] [Algebra k H] [IsScalarTower k K H]

theorem UpperTheory.V.CF.resTo_commutes [Normal k K] (σ : Gal(H/k)) (x : K) :
    algebraMap K H (resTo k K H σ x) = σ (algebraMap K H x) := by sorry
