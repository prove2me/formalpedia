-- Prove2me | Theorems.hex_3d.hex_48.Thm_Formalism_L2_Col_free_point_block_entry
-- name    : Formalism.L2.Col.free_point_block_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:35.149522+00:00
-- url     : https://prove2.me/theorems/3d484a5f-a723-50d3-a49c-5c69d99ef55b
-- title:
--   Col: free point block entry
-- statement:
--   The Col construction uses the free point block entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L462-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L462-L464

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}

theorem Formalism.L2.Col.free_point_block_entry (yj : HomE E n' n) (u : Loc.FC n' (c + 1) n c → E) (s : Fin n') (l : Fin n) :
    Loc.xx1 yj u (Pi.single (Fin.castAdd (c + 1) s) 1) (Fin.castAdd c l) = yj (Pi.single s 1) l := by sorry
