-- Prove2me | Theorems.hex_3e.hex_ee.Thm_GlobalTheory_CompanionTheory_ReorderRev_rel_comp_perm
-- name    : GlobalTheory.CompanionTheory.ReorderRev.rel_comp_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:57:02.146546+00:00
-- url     : https://prove2.me/theorems/3eee7e97-4695-539b-9faf-2ed63614cbf3
-- title:
--   Reorder Rev: rel comp perm
-- statement:
--   The Reorder Rev construction uses the rel comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L40-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L40-L87

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {α : Type*} {h : ℕ}

theorem GlobalTheory.CompanionTheory.ReorderRev.rel_comp_perm (r : (Fin h → α) → (Fin h → α) → Prop) (hrefl : ∀ f, r f f)
    (htrans : ∀ f g l, r f g → r g l → r f l) (U : α → α → Prop)
    (hswap : ∀ (f : Fin h → α) (i j : Fin h), (j : ℕ) = i + 1 → U (f i) (f j) → r f (f ∘ Equiv.swap i j))
    (f : Fin h → α) (σ : Equiv.Perm (Fin h))
    (hσ : ∀ u v, u < v → σ.symm v < σ.symm u → U (f u) (f v)) : r f (f ∘ σ) := by sorry
