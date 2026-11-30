-- Prove2me | Theorems.hex_07.hex_af.Thm_Formalism_MainNotions_BridgeLemma_iroot_mem
-- name    : Formalism.MainNotions.BridgeLemma.iroot_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:52.180748+00:00
-- url     : https://prove2.me/theorems/07afacc5-464c-5a2c-96ab-59fe98dad48e
-- title:
--   Bridge Lemma: iroot mem
-- statement:
--   The Bridge Lemma construction uses the iroot mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdRoot.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdRoot.lean#L10-L12

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_bf.hex_d3.Def_Lemmata_GeneralBFactUpperVersion_Imports
import Definitions.hex_0f.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.BridgeLemma.iroot_mem {R : Type} [CommRing R] [IsDomain R] (ζ : R) (M : ℕ) (P : Ideal R) (h1 : ζ ≠ 1) (hM : ζ ^ M = 1)
    (hP : ζ - 1 ∈ P) : (M : R) ∈ P := by sorry
