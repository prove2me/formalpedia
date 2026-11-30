-- Prove2me | Theorems.hex_00.hex_81.Thm_DiscreteGroups_sglob_DzFp_colElt_mem
-- name    : DiscreteGroups.sglob.DzFp.colElt_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:00.209901+00:00
-- url     : https://prove2.me/theorems/0081b8cc-19c2-52ac-b80e-f6986dda86af
-- title:
--   Dz Fp: col Elt mem
-- statement:
--   The Dz Fp construction uses the col Elt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L80-L90

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzFp.colElt_mem {n : ℕ} (a : Fin n → R) (c : Fin n) (ha : a c = 0) (h : ∀ r, c < r → a r = 0) :
    colElt a c ha ∈ unipB R (Fin n) := by sorry
