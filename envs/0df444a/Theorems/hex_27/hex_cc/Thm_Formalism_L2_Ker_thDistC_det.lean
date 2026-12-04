-- Prove2me | Theorems.hex_27.hex_cc.Thm_Formalism_L2_Ker_thDistC_det
-- name    : Formalism.L2.Ker.thDistC_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:21.769147+00:00
-- url     : https://prove2.me/theorems/27cceef9-42d4-5395-b3d1-22228865fa58
-- title:
--   Ker: th Dist C det
-- statement:
--   The Ker construction uses the th Dist C det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L128-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L128-L148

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
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E)))
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
variable (D : ℕ)

theorem Formalism.L2.Ker.thDistC_det (sS sT : SB → X.E → X.K) (ha : MuDetLaw a mI sS) (hb : MuDetLaw b mI sS) (hi : UnitInv sS sT)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB)
    (c : ℕ) (x : HomE X.E a b) (κ : ∀ P : SB, ↥(GLint X.E a P.1)) (κ' : ∀ P : SB, ↥(GLint X.E b P.1)) :
    thDistC A Sall SB D sel mU mI lam lam' n N (fun P => fr P * (κ P).1) N' (fun P => fr' P * (κ' P).1) c x =
      (∏ P : SB, sS P (LinearEquiv.det (κ P).1 : X.Eˣ) * sT P (LinearEquiv.det (κ' P).1 : X.Eˣ)) •
        thDistC A Sall SB D sel mU mI lam lam' n N fr N' fr' c x := by sorry
