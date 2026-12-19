-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.smul_div_eq_of_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:19:42.541804+00:00
-- url     : https://prove2.me/submissions/653b60c6-6fec-436a-ad3b-78a08a721b2b

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {R E G : Type*} [CommRing R] [Field E] [Group G] [MulSemiringAction G E]
    (ι : R →+* E) (g : G → R →+* R) (hιg : ∀ σ x, ι (g σ x) = σ • ι x) {x y : R} (hy : ι y ≠ 0)
    (hgy : ∀ σ, ι (g σ y) ≠ 0) (h : ∀ σ, g σ x * y = x * g σ y) (σ : G) :
    σ • (ι x / ι y) = ι x / ι y := by
  rw [smul_div₀', ← hιg, ← hιg, div_eq_div_iff (hgy σ) hy, ← map_mul, ← map_mul, h σ]
end GroundTheory.PAdicHodge.WAFrac
