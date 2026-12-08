-- Prove2me | Theorems.hex_26.hex_28.Thm_Formalism_L2_Col_recDGamC_dvd
-- name    : Formalism.L2.Col.recDGamC_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:05:49.411148+00:00
-- url     : https://prove2.me/theorems/2628f3a3-de34-54aa-928a-21a4d35c0ee5
-- title:
--   Col: rec DGam C dvd
-- statement:
--   The Col construction uses the rec DGam C dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean#L60-L65

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)

theorem Formalism.L2.Col.recDGamC_dvd (hX : X.Ok) (u : Pr.Word) (j : ℕ) (hj : j ≤ R.m) (c : StClC W Λ u j) :
    Nat.card (FamStab (stepF W Λ u j) c) ∣ recDGamC W Λ hX := by sorry
