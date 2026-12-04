-- Prove2me | Theorems.hex_0e.hex_ed.Thm_Formalism_L2_Col_mem_heckeSet_iff_symm
-- name    : Formalism.L2.Col.mem_heckeSet_iff_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:15:40.134153+00:00
-- url     : https://prove2.me/theorems/0eed73de-e904-57e8-8857-979b159a05cd
-- title:
--   Col: mem hecke Set iff symm
-- statement:
--   The Col construction uses the mem hecke Set iff symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L153-L161

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.mem_heckeSet_iff_symm (Q : HeightOneSpectrum (𝓞 E)) {i : ℕ} (d e : DecoSet E n ST SG) :
    e ∈ d.heckeSet Q.asIdeal i ↔ d ∈ e.heckeSet (conjPrime₂ Q).asIdeal i := by sorry
