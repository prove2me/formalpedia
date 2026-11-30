-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_nablaLTw_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:55:51.720102+00:00
-- url     : https://prove2.me/submissions/ad46bba5-d521-4ab2-af6e-69d351fe7a90

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_77.hex_3f.Thm_Formalism_GradedWeylDivisibility_nablaLLe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) (hF : F ∈ nablaLTw O Kf m lam g) :
    F ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf lam) := by
  obtain ⟨F', hF', rfl⟩ := hF
  exact Submodule.smul_mem _ _ (nablaLLe O Kf (m + 1) (m + 1) _ g hg F' hF')
end Formalism.MainNotions.G.LatticeSystems
