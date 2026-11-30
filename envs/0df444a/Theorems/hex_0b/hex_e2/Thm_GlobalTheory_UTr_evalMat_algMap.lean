-- Prove2me | Theorems.hex_0b.hex_e2.Thm_GlobalTheory_UTr_evalMat_algMap
-- name    : GlobalTheory.UTr.evalMat_algMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T21:21:13.374828+00:00
-- url     : https://prove2.me/theorems/0be2e122-651a-4fa1-8a8e-ba5712bec8dd
-- title:
--   UTr: eval Mat alg Map
-- statement:
--   The UTr construction uses the eval Mat alg Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AevalRootEqZeroIff.lean#L517-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AevalRootEqZeroIff.lean#L517-L526

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_2f.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AevalRootEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.UTr
variable {B B' : Type} [CommRing B] [CommRing B'] (s : B →+* B) {s' : B' →+* B'}
variable {s}
variable (P : Csr s)
variable {n : Type} [Fintype n] [DecidableEq n]
variable {J : Matrix n n B}
variable {P}
variable {x x' : Alg P}

theorem GlobalTheory.UTr.evalMat_algMap {Q : Csr s'} (φ : B →+* B') (h : Q.1 ∣ P.1.map φ) {g : Matrix n n B} (hg : aeval g P.1 = 0)
    (hg' : aeval (g.map φ) Q.1 = 0) (z : Alg P) : evalMat Q _ hg' (algMap φ h z) = (evalMat P g hg z).map φ := by sorry
