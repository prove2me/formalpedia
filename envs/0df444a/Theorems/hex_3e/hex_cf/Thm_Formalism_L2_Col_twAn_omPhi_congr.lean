-- Prove2me | Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Col_twAn_omPhi_congr
-- name    : Formalism.L2.Col.twAn_omPhi_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:17:51.419528+00:00
-- url     : https://prove2.me/theorems/3ecf4847-62a2-5b51-9f50-56eec02a99e4
-- title:
--   Col: tw An om Phi congr
-- statement:
--   The Col construction uses the tw An om Phi congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L476-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L476-L516

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.twAn_omPhi_congr {i : ℕ} (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) (hq : (qOf P.1).Prime) (hi : i + 2 ≤ R.m)
    (hal : AutY X R i) (hbe : AutY X R (i + 1)) (hba : TwBdd (Pr := Pr) i P.1 hal) (hbb : TwBdd (Pr := Pr) (i + 1) P.1 hbe)
    {B : ℕ} (hB : i + 1 ≤ B) (y y' : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (hyy : ∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ B)⁻¹ * (y' (Pi.single s 1) l - y (Pi.single s 1) l))) :
    omPhi Ch sel mu cst i P hal hbe y' = omPhi Ch sel mu cst i P hal hbe y := by sorry
