-- Prove2me | Theorems.hex_17.hex_d8.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_product_two_contragredient_equiv
-- name    : GlobalTheory.CompanionTheory.BZShell.SwapPair.product_two_contragredient_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:30.452693+00:00
-- url     : https://prove2.me/theorems/17d83cb5-d5ee-5962-9a41-5df10aa31f11
-- title:
--   Swap Pair: product two contragredient equiv
-- statement:
--   The Swap Pair construction uses the product two contragredient equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L105-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L105-L132

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZShell.SwapPair.product_two_contragredient_equiv {a : ℕ} (σ : IrrRep (GL (Fin a) k))
    (hirr : (multiProd (GlobalTheory.Published.consecBlocks 2 a) (segTerm σ.ρ 2)).IsIrreducible) :
    Nonempty ((prod2 (k := k) rfl (contra σ.ρ) (twist (contra σ.ρ) (dpow a (-1)))).Equiv
      (contra (prod2 (k := k) rfl (twist σ.ρ (dpow a 1)) σ.ρ))) := by sorry
