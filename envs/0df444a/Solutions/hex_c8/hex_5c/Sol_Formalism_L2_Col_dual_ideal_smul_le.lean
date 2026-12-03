-- Prove2me | solution 1 for Formalism.L2.Col.dual_ideal_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:33:15.191493+00:00
-- url     : https://prove2.me/submissions/ada24fcc-79ea-4721-a31b-d448bf8869aa

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) {Z H : Submodule (𝓞 E) (Sp E n)}
    (huZ : IsUnimodular (hStd E n) Z) (huH : IsUnimodular (hStd E n) H) (h : Q.asIdeal • Z ≤ H) :
    (conjPrime₂ Q).asIdeal • H ≤ Z := by
  have hd := dual_anti h
  rw [show dual (hStd E n) H = H from huH] at hd
  refine Submodule.smul_le.mpr fun r hr x hx => ?_
  have hr' : cO E r ∈ Q.asIdeal := Ideal.mem_comap.mp hr
  have hx' := (mem_dual_smul Q.asIdeal Z x).mp (hd hx) (cO E r) hr'
  rw [cO_cO, show dual (hStd E n) Z = Z from huZ] at hx'
  exact hx'
end Formalism.L2.Col
