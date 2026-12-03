-- Prove2me | Theorems.hex_0d.hex_ac.Thm_Formalism_L2_Col_exists_finite_reps
-- name    : Formalism.L2.Col.exists_finite_reps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:26.121553+00:00
-- url     : https://prove2.me/theorems/0dacd606-e1ae-51dd-8a0f-5f784aaaa6de
-- title:
--   Col: exists finite reps
-- statement:
--   The Col construction uses the exists finite reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1766-L1782
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1766-L1782

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.exists_finite_reps {N : Submodule (𝓞 E) (Sp E n)} (hN : N.FG)
    (P : HeightOneSpectrum (𝓞 E)) :
    ∃ R : Set (Sp E n), R.Finite ∧ ∀ x ∈ N, ∃ r ∈ R, x - r ∈ P.asIdeal • N := by sorry
