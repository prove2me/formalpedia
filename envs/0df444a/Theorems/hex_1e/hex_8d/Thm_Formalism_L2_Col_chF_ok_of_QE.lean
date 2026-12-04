-- Prove2me | Theorems.hex_1e.hex_8d.Thm_Formalism_L2_Col_chF_ok_of_QE
-- name    : Formalism.L2.Col.chF_ok_of_QE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:32.999759+00:00
-- url     : https://prove2.me/theorems/1e8dd2cf-46ee-5d9a-a7bf-4a6dc50fe113
-- title:
--   Col: ch F ok of QE
-- statement:
--   The Col construction uses the ch F ok of QE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TargetChF.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TargetChF.lean#L89-L91

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_85.hex_27.Def_Formalism_LocalToGlobal_Columns_TargetChF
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))

theorem Formalism.L2.Col.chF_ok_of_QE (hX : X.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (u : Pr.Word) (j : ℕ) : (chF W sel mu L u j).Ok := by sorry
