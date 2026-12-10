-- Prove2me | Theorems.hex_2e.hex_99.Thm_Formalism_L2_Col_twOmPhi_eq
-- name    : Formalism.L2.Col.twOmPhi_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:42:37.076378+00:00
-- url     : https://prove2.me/theorems/2e998d04-6ccc-54e3-b3da-f7be6dc20f74
-- title:
--   Col: tw Om Phi eq
-- statement:
--   The Col construction uses the tw Om Phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L91-L94

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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

theorem Formalism.L2.Col.twOmPhi_eq (c : LocCst X (rowSG Pr sel mu)) (i : ℕ) (P : rowSG Pr sel mu) (hal : AutY X R i) (g : AutY X R (i + 1))
    (x : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    omPhi Ch sel mu c i P hal g x = twOmS (Ch := Ch) c i P hal g * PhiAt Ch mu c.sharp i P.1 (g.symm.toLinearMap ∘ₗ x ∘ₗ hal.toLinearMap) := by sorry
