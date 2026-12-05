-- Prove2me | Theorems.hex_2d.hex_68.Thm_UpperTheory_V_WeylC_eOf_conj
-- name    : UpperTheory.V.WeylC.eOf_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:43:38.057332+00:00
-- url     : https://prove2.me/theorems/2d688e21-d2df-561b-a688-d8dab9f39a7c
-- title:
--   Weyl C: e Of conj
-- statement:
--   The Weyl C construction uses the e Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L39-L42

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.WeylC.eOf_conj {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] {M : GL (Fin a) (Cinf E) → Matrix ι κ ℂ} (h : IsReg M)
    (B : Matrix ι' ι ℂ) (A : Matrix κ κ' ℂ) (τ : E →+* ℂ) (i j : Fin a) :
    eOf (fun y => B * M y * A) τ i j = B * eOf M τ i j * A := by sorry
