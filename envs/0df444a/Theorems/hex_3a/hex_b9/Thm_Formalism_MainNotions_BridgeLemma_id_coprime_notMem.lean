-- Prove2me | Theorems.hex_3a.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_id_coprime_notMem
-- name    : Formalism.MainNotions.BridgeLemma.id_coprime_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:05.820058+00:00
-- url     : https://prove2.me/theorems/3ab98275-344e-408c-82fe-72118c678557
-- title:
--   Bridge Lemma: id coprime not Mem
-- statement:
--   The Bridge Lemma construction uses the id coprime not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/UnitriangularFrameLift.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/UnitriangularFrameLift.lean#L46-L58

import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_bf.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ClauseAOfIdentityFlag
import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.id_coprime_notMem {R : Type} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤) (a b : ℕ) (h : Nat.Coprime a b)
    (ha : (a : R) ∈ P) : (b : R) ∉ P := by sorry
