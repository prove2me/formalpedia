-- Prove2me | Theorems.hex_2a.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_nrmM_laws
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.nrmM_laws
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:06:23.962483+00:00
-- url     : https://prove2.me/theorems/2ac9b468-8efd-53f6-bf34-b3cc607e2945
-- title:
--   Good Basis Central Idempotents: nrm M laws
-- statement:
--   The Good Basis Central Idempotents construction uses the nrm M laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L173-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L173-L187

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.nrmM_laws (T : Core D) (j : ℕ) (lp : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtM j lp) :
    (∀ f, 0 ≤ T.nrmM j lp y f) ∧ T.nrmM j lp y 0 = 0 ∧
      (∀ f g, T.nrmM j lp y (f + g) ≤ max (T.nrmM j lp y f) (T.nrmM j lp y g)) ∧
      ∀ (x : T.Q.c.F) f, T.nrmM j lp y (x • f) = FinitePlace.mk lp x * T.nrmM j lp y f := by sorry
