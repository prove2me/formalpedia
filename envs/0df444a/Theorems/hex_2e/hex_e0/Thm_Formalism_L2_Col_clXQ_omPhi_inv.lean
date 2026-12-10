-- Prove2me | Theorems.hex_2e.hex_e0.Thm_Formalism_L2_Col_clXQ_omPhi_inv
-- name    : Formalism.L2.Col.clXQ_omPhi_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:44:50.831955+00:00
-- url     : https://prove2.me/theorems/2ee08755-ca73-5e52-90a3-e0617bc2354b
-- title:
--   Col: cl XQ om Phi inv
-- statement:
--   The Col construction uses the cl XQ om Phi inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L304-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L304-L313

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.clXQ_omPhi_inv {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hq : (qOf w.1).Prime) (hi : i + 2 ≤ R.m) {hal : AutY X R i}
    {hbe : AutY X R (i + 1)} (hba : TwBdd (Pr := Pr) i w.1 hal) (hbb : TwBdd (Pr := Pr) (i + 1) w.1 hbe)
    (x z : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (hz : ∀ s l, IntAt w.1 (((qOf w.1 : X.E) ^ (i + 1))⁻¹ * z (Pi.single s 1) l)) :
    omPhi Ch sel mu cst i w hal hbe (x + z) = omPhi Ch sel mu cst i w hal hbe x := by sorry
