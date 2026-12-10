-- Prove2me | Theorems.hex_17.hex_9a.Thm_Formalism_L2_Col_doubleCoset_of_leftR1
-- name    : Formalism.L2.Col.doubleCoset_of_leftR1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:34.371647+00:00
-- url     : https://prove2.me/theorems/179aca8f-f4bc-5508-945c-5a124ed3d3b6
-- title:
--   Col: double Coset of left R1
-- statement:
--   The Col construction uses the double Coset of left R1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L185-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L185-L206

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem Formalism.L2.Col.doubleCoset_of_leftR1 {m2 : ℕ} (hm : R.m = m2 + 2) (hsq : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.sq P ≠ 0)
    (HL : UnfoldingNonvanishingLeftCoset Ch sel mu cst m2) : UnfoldingNonvanishingDoubleCoset Ch sel mu cst m2 := by sorry
