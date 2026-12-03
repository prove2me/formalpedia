-- Prove2me | solution 1 for Formalism.L2.Col.ideal_smul_topNeighbour_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:33:34.781849+00:00
-- url     : https://prove2.me/submissions/a1936cdf-7ed0-443e-bf45-e908f1abfca5

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_topNeighbour_inf_eq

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
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ Q ≠ Q) {N Z H : Submodule (𝓞 E) (Sp E n)} {j : ℕ}
    (hN : Submodule.IsLattice E N) (huN : IsUnimodular (hStd E n) N) (huZ : IsUnimodular (hStd E n) Z)
    (huH : IsUnimodular (hStd E n) H) (hZ : IsHeckeNbr Q.asIdeal n N Z) (hH : IsHeckeNbr Q.asIdeal j N H) :
    Q.asIdeal • Z ≤ H := by
  have h2 := hH.2.1
  rw [conjIdeal_asIdeal] at h2
  calc Q.asIdeal • Z ≤ Z ⊓ N := le_inf Submodule.smul_le_right hZ.1
    _ = (conjPrime₂ Q).asIdeal • N := topNeighbour_inf_eq Q hN hZ
    _ ≤ H := h2
end Formalism.L2.Col
