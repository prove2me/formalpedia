-- Prove2me | Theorems.hex_43.hex_11.Thm_Formalism_L2_Ker_ad_xiL_sum
-- name    : Formalism.L2.Ker.ad_xiL_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:59:22.381913+00:00
-- url     : https://prove2.me/theorems/4311acc2-cd82-5028-82e9-f5c32e527b16
-- title:
--   Ker: ad xi L sum
-- statement:
--   The Ker construction uses the ad xi L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1775-L1788
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1775-L1788

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.ad_xiL_sum {κ : Type} (H : Sesq V) (α : V → ℂ) (vol : ℝ) (SX SA SB : Finset V) (s : Finset κ) (Φ : κ → V → ℂ) (e : V → ℂ) (z : V) :
    xiL H α vol SX SA SB (fun t => ∑ i ∈ s, Φ i t) e z = ∑ i ∈ s, xiL H α vol SX SA SB (Φ i) e z := by sorry
