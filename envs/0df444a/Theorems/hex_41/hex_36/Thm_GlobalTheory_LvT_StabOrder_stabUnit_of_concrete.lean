-- Prove2me | Theorems.hex_41.hex_36.Thm_GlobalTheory_LvT_StabOrder_stabUnit_of_concrete
-- name    : GlobalTheory.LvT.StabOrder.stabUnit_of_concrete
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:30.311313+00:00
-- url     : https://prove2.me/theorems/4136afab-1cd9-5e5f-b632-1ef8b860a1c2
-- title:
--   Stab Order: stab Unit of concrete
-- statement:
--   The Stab Order construction uses the stab Unit of concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L179-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L179-L205

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.StabOrder.stabUnit_of_concrete (X : Ch D u) {F : Fields} (hF : F.Ok) {Pr : Primes F} (W : Wts F Pr.Word D.R) {a : ℝ}
    (hS : Sizes Pr W a) (u' : Pr.Word) (hT : Pr.T u' = X.A.T)
    (sel : HeightOneSpectrum (𝓞 F.F) → HeightOneSpectrum (𝓞 F.E)) {S : Set ℕ} (mu : Tup F.F F.E F.K S)
    (cst : LocCst F (rowSG Pr sel mu)) (L : ChIdx F Pr D.R (QE sel (mu : Chr F.F F.E F.K)))
    (m2 : ℕ) (hm : D.R.m = m2 + 2) (b : L.β (m2 + 1)) (hY : YbHyp (R := D.R) sel mu cst L u' m2 b)
    (Λ : LevFam F.E F.K (D.R.N D.R.m) Pr.vGs) (Θ : LevQFam F.E F.K (D.R.N D.R.m) (QE sel (mu : Chr F.F F.E F.K)))
    (hlow : ∀ i, i ≤ m2 → ∀ c : X.C.cls i, ∃ (β : L.β i) (p : ((chF W sel mu L u' i).mem β).D),
      Nonempty (X.C.stab i c ≃* MulAction.stabilizer ((chF W sel mu L u' i).mem β).G p))
    (hmid : ∀ c : X.C.cls (m2 + 1), ∃ p : (ybCpl W sel mu cst L u' m2 b hY).Pts,
      Nonempty (X.C.stab (m2 + 1) c ≃* pairStab (ybCpl W sel mu cst L u' m2 b hY) p))
    (htop : ∀ c : X.C.cls D.R.m, ∃ p : (frmGSD (colValF W sel mu u' D.R.m) Λ Θ).D,
      Nonempty (X.C.stab D.R.m c ≃* MulAction.stabilizer (frmGSD (colValF W sel mu u' D.R.m) Λ Θ).G p)) :
    StabUnit X := by sorry
