-- Prove2me | Theorems.hex_1c.hex_dd.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:44.542364+00:00
-- url     : https://prove2.me/theorems/1cdd76de-edbe-5662-9bd4-d4ef1e56f2b5
-- title:
--   Idele Class Limit: abstract Symbol idele Class Norm
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol idele Class Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L64-L81

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K L K' L' : FiniteSubfield} [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [hKL' : Fact (K' ≤ L')]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm (hK : K ≤ K') (hL : L ≤ L') (c : IdeleClassGroup K'.1)
    (g : K'.1.fixingSubgroup) (hg : abstractSymbol K' L' c = Abelianization.of (restrictHom g)) :
    abstractSymbol K L (FiniteSubfield.ideleClassNorm hK c) =
      Abelianization.of (restrictHom (⟨g, IntermediateField.fixingSubgroup_le
        (show K.1 ≤ K'.1 from hK) g.2⟩ : K.1.fixingSubgroup)) := by sorry
