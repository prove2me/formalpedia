-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.cyc_natCast_mem_hcompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:33.517998+00:00
-- url     : https://prove2.me/submissions/9c0baa84-3765-479f-81c5-1caa61baa88b

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (p : Ideal (𝓞 E)) (T : ℕ) (hT : ((T : ℕ) : 𝓞 E) ∉ p) :
    ((T : ℕ) : 𝓞 E) ∈ hcompl (K := E) p := by
  unfold hcompl
  apply Submonoid.subset_closure
  refine ⟨hT, fun t ht => ?_⟩
  have e : t = ((T : ℕ) : 𝓞 E) := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [ht, map_natCast, star_natCast]
  rw [e]
  exact hT
end Formalism.MainNotions.BridgeRowsGenus
