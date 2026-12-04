-- Prove2me | solution 1 for Formalism.L2.Ker.thDistC_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:02:20.017826+00:00
-- url     : https://prove2.me/submissions/ca7d1af2-6400-42a9-8e3e-67fbad93107e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_43.hex_ef.Thm_Formalism_L2_Ker_thDistC_cong
import Theorems.hex_27.hex_cc.Thm_Formalism_L2_Ker_thDistC_det
import Theorems.hex_1e.hex_7e.Thm_Formalism_L2_Ker_thDistC_add
import Theorems.hex_9c.hex_b5.Thm_Formalism_L2_Ker_thDistC_equiv
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
namespace Formalism.L2.Ker
theorem _root_.solution (hD : 0 < D) (rho : UF X.E a →* Module.End X.K (DIV.VV X.K lam)) (rho' : UF X.E b →* Module.End X.K (DIV.VV X.K lam'))
    (sS sT : SB → X.E → X.K) (hfin : LatFin (X := X) a b Sall) (hadd : A.JetAdd a b Sall D)
    (heq : ThEquivP (thDistC A Sall SB D sel mU mI lam lam' n) Sall D rho rho')
    (ha : MuDetLaw a mI sS) (hb : MuDetLaw b mI sS) (hi : UnitInv sS sT) :
    ThDist.Ok (thDistC A Sall SB D sel mU mI lam lam' n) Sall D rho rho' sS sT where
  cong := fun N fr N' fr' c x x' _ _ h => thDistC_cong A Sall SB sel mU mI lam lam' n D N fr N' fr' c x x' h
  add := fun N fr N' fr' c c' x hN hN' hc hc' hd hx =>
    thDistC_add A Sall SB sel mU mI lam lam' n D hfin hadd N fr N' fr' c c' x hc hc' ⟨hN, hN', Nat.mul_pos hc hc', hd, hx⟩
  equiv := thDistC_equiv A Sall SB sel mU mI lam lam' n D hD rho rho' heq
  det := fun N fr N' fr' c x κ κ' _ _ => thDistC_det A Sall SB sel mU mI lam lam' n D sS sT ha hb hi N fr N' fr' c x κ κ'
end Formalism.L2.Ker
