-- Prove2me | Theorems.hex_2e.hex_fd.Thm_Formalism_L2_Ker_lf_gcd
-- name    : Formalism.L2.Ker.lf_gcd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:55:38.885497+00:00
-- url     : https://prove2.me/theorems/2efd173d-9154-52e2-b1c0-0b82fa2ef00e
-- title:
--   Ker: lf gcd
-- statement:
--   The Ker construction uses the lf gcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L867-L891
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L867-L891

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem Formalism.L2.Ker.lf_gcd (S : Finset (HeightOneSpectrum (𝓞 E))) (M : Submodule (𝓞 E) (HomE E a b)) (c₁ c₂ : ℕ) (h₁ : 0 < c₁) {s : HomE E a b}
    (hs : s ∈ halfAO S M c₁) (hs₂ : ∀ Q ∈ S, (c₂ : E) • s ∈ localization₂ Q.asIdeal M) : s ∈ halfAO S M (Nat.gcd c₁ c₂) := by sorry
