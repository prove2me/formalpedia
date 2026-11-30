-- Prove2me | Theorems.hex_18.hex_0c.Thm_DiscreteGroups_sglob_DzFp_colElt_comm
-- name    : DiscreteGroups.sglob.DzFp.colElt_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:12.890539+00:00
-- url     : https://prove2.me/theorems/180cadba-bc81-5daa-837a-2fcb564abe35
-- title:
--   Dz Fp: col Elt comm
-- statement:
--   The Dz Fp construction uses the col Elt comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L114-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L114-L129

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

theorem DiscreteGroups.sglob.DzFp.colElt_comm {n : ℕ} (Y : GL (Fin n) R) (c j : Fin n) (s : R)
    (hrow : ∀ k, (Y : Matrix (Fin n) (Fin n) R) c k = (1 : Matrix (Fin n) (Fin n) R) c k)
    (h1 : s * (Y : Matrix (Fin n) (Fin n) R) c j = 0) (h2 : (Pi.single j s : Fin n → R) c = 0) :
    colElt (fun r => s * (Y : Matrix (Fin n) (Fin n) R) r j) c h1 * Y = Y * colElt (Pi.single j s) c h2 := by sorry
