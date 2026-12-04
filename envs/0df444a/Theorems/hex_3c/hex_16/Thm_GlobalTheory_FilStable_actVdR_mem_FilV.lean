-- Prove2me | Theorems.hex_3c.hex_16.Thm_GlobalTheory_FilStable_actVdR_mem_FilV
-- name    : GlobalTheory.FilStable.actVdR_mem_FilV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:50:50.109147+00:00
-- url     : https://prove2.me/theorems/3c16fc61-1128-5c2b-bfbd-d310a6afcd7c
-- title:
--   Fil Stable: act Vd R mem Fil V
-- statement:
--   The Fil Stable construction uses the act Vd R mem Fil V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActVdRMemTensorDeRhamFiltration.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActVdRMemTensorDeRhamFiltration.lean#L10-L22

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActVdRMemTensorDeRhamFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.FilStable

theorem GlobalTheory.FilStable.actVdR_mem_FilV : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (V : Type) [AddCommGroup V]
    [Module ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V) (a : ℤ) (g : ↥(GK K))
    (y : V ⊗[ℚ_[l]] P.R.BdR), y ∈ FilV (P.PD K) (LL := ℚ_[l]) (V := V) a →
      actVdR (P.PD K) ρ g y ∈ FilV (P.PD K) (LL := ℚ_[l]) (V := V) a := by sorry
