-- Prove2me | Theorems.hex_30.hex_66.Thm_Formalism_L2_Ker_rf_facts
-- name    : Formalism.L2.Ker.rf_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:58:16.540255+00:00
-- url     : https://prove2.me/theorems/3066ee97-225f-51fe-923c-bcbf99bea1e9
-- title:
--   Ker: rf facts
-- statement:
--   The Ker construction uses the rf facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1585-L1606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1585-L1606

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℕ}

theorem Formalism.L2.Ker.rf_facts (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) (AA0 : Submodule (𝓞 E) E) (SS : Finset (HeightOneSpectrum (𝓞 E)))
    (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS) (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (hcD : c ∣ D) :
    AC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c ≤ LamC emb δ AA0 N N' ∧
    BC emb δ AA0 SS N N' c ≤ (AC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c) ⊔ (BC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c) ∧
    LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' D ≤ AC emb δ AA0 SS N N' c ∧
    ∀ r ∈ LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' c, ∃ u ∈ LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' D, u - r ∈ BC emb δ AA0 SS N N' c := by sorry
