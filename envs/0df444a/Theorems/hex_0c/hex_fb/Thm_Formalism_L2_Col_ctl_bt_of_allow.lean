-- Prove2me | Theorems.hex_0c.hex_fb.Thm_Formalism_L2_Col_ctl_bt_of_allow
-- name    : Formalism.L2.Col.ctl_bt_of_allow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:47:25.601614+00:00
-- url     : https://prove2.me/theorems/0cfb9f1b-103c-55b9-ab17-f09acc8d4caa
-- title:
--   Col: ctl bt of allow
-- statement:
--   The Col construction uses the ctl bt of allow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L187-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L187-L202

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.ctl_bt_of_allow {n k₀ rS r t : ℕ} (hkr : k₀ + rS ≤ r) (M : Matrix (Fin n) (Fin n) κ)
    (hpat : ∀ P P' : Fin n, P ≠ P' → M P P' ≠ 0 → slAllowY k₀ rS r t P.1 P'.1) :
    M.BlockTriangular fun l => betaExponentOfRanks k₀ rS r t l.1 := by sorry
