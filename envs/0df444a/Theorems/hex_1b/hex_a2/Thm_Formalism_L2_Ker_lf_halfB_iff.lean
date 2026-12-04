-- Prove2me | Theorems.hex_1b.hex_a2.Thm_Formalism_L2_Ker_lf_halfB_iff
-- name    : Formalism.L2.Ker.lf_halfB_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:55:43.707805+00:00
-- url     : https://prove2.me/theorems/1ba28ab6-c7b3-5445-b0f1-ea7d61089acd
-- title:
--   Ker: lf half B iff
-- statement:
--   The Ker construction uses the lf half B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1073-L1089
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1073-L1089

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
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
variable {a b}

theorem Formalism.L2.Ker.lf_halfB_iff (hAA : A.AAUnit Sall) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (hN : N.FG) {c g : ℕ} (hc : 0 < c)
    (hg : 0 < g) {w : HomE X.E a b} (hw : w ∈ halfAO Sall (perO A.AA N N') g) :
    w ∈ halfBO Sall (perO A.AA N N') c ↔ w ∈ mulLat c (homAt Sall N N') := by sorry
