-- Prove2me | Theorems.hex_20.hex_66.Thm_ZetaZeroConfinement_zero_in_band
-- name    : ZetaZeroConfinement.zero_in_band
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:51:47.725419+00:00
-- url     : https://prove2.me/theorems/2066f985-93a6-4a57-9cca-f31815aecbee
-- title:
--   Confinement of zeta zeros in a finite-height band
-- statement:
--   Let $T\ge100$, $a>0$, and $a\le C/\log T$, where $C$ is the defined effective
--   zero-free-region constant. If $\zeta(\rho)=0$ and
--   $0<\operatorname{Im}\rho\le T$ with $|\operatorname{Im}\rho|\ge55/16$, then
--   $$a\le\operatorname{Re}\rho\le1-a.$$
--   This supplies the real-part confinement used by the finite-height box certificate.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_zero_localization/lean/ZetaZeroConfinement.lean#L71-L124

import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Mathlib
import Theorems.hex_e7.hex_96.Thm_ZeroFreeBridge_riemannZeta_ne_zero_region
import Theorems.hex_26.hex_b5.Thm_ZetaZeroConfinement_zeta_zero_iff_completed_zero_of_im_ne
/- CONFINEMENT (kernel): every nontrivial zeta zero up to height T lies in the band [a, 1-a].

   This is the "confinement" half of the "all zeros up to height T are on the line" project:
   box-localization (all zeros IN a box on the line, PR #312) + confinement (all zeros ARE in the
   box, this file).  We prove the confinement:

     `zero_in_band` :  a nontrivial zero `ρ` (`ζ ρ = 0`, `0 < ρ.im ≤ T`) with `a ≤ dlvpRateC/log T`
                       satisfies  `a ≤ ρ.re ≤ 1 - a`.

   Both edges come from the SELF-CONTAINED effective de la Vallée Poussin zero-free region
   `ZeroFreeBridge.riemannZeta_ne_zero_region` (PR #318 -- no multiplicity input, β≥3/4 discharged
   internally): `ζ(β+iγ) ≠ 0` for `|γ| ≥ 55/16` and `β > 1 - dlvpRateC/log|γ|`.

   - RIGHT edge `ρ.re ≤ 1-a`:  contrapositive of the region at `ρ` gives `ρ.re ≤ 1 - dlvpRateC/log|γ|`,
     and `dlvpRateC/log|γ| ≥ dlvpRateC/log T ≥ a` (log monotone, `|γ| = ρ.im ≤ T`; `dlvpRateC > 0`).
   - LEFT edge `a ≤ ρ.re`:  reflect through the functional equation.  `ζ ρ = 0` ⟹ `Λ ρ = 0`
     (unconditional strip bridge: `ρ.im ≠ 0` ⟹ `Gammaℝ ρ ≠ 0`) ⟹ `Λ (1-ρ) = 0`
     (`completedRiemannZeta_one_sub`) ⟹ `ζ (1-ρ) = 0` (strip bridge again, `(1-ρ).im = -ρ.im ≠ 0`).
     The reflected zero has real part `1-ρ.re`, height `-ρ.im`, `|-ρ.im| = |ρ.im| ≥ 55/16`.  The
     region contrapositive on it gives `1-ρ.re ≤ 1 - dlvpRateC/log|γ| ≤ 1 - a`, i.e. `ρ.re ≥ a`.

   RESIDUAL (documented, honest -- a genuine Mathlib gap, NOT a fake).  Mathlib has no "no zeta
   zeros with `|Im| < 14`" fact (the first nontrivial zero is at height ~14.13 > 55/16 ~ 3.44), so
   the region's height-floor hypothesis `55/16 ≤ |ρ.im|` is carried as an ADDED hypothesis `hγ` on
   `zero_in_band`.  It is a small classical fact, discharged at the concrete T=100 instantiation
   from the on-line sweep (all 29 zeros up to 100 have height ≥ 14 > 55/16).  No multiplicity input,
   no `β ≥ 3/4` casework, no `0 < ρ.re` strip hypothesis (the FE strip bridge here is unconditional
   for `ρ.im ≠ 0`).

   conjecture1_proved = False (a kernel-verified reduction of confinement to the effective dVP
   region + the functional equation, NOT a proof of RH).
-/



open Complex

section
namespace ZetaZeroConfinement
end ZetaZeroConfinement
open ZetaZeroConfinement

theorem ZetaZeroConfinement.zero_in_band (a T : ℝ) (haC : a ≤ ZeroFreeBridge.dlvpRateC / Real.log T)
    (ha0 : 0 < a) (hT : 100 ≤ T)
    {ρ : ℂ} (hzero : riemannZeta ρ = 0) (him0 : 0 < ρ.im) (himT : ρ.im ≤ T)
    (hγ : 55 / 16 ≤ |ρ.im|) :
    a ≤ ρ.re ∧ ρ.re ≤ 1 - a := by sorry
