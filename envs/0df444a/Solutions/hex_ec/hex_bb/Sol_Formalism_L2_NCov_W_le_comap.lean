-- Prove2me | solution 1 for Formalism.L2.NCov.W_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:45.696902+00:00
-- url     : https://prove2.me/submissions/c6d259e8-337b-48e4-9185-594feaa9f64f

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Theorems.hex_33.hex_f1.Thm_Formalism_L2_NCov_commute_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {S : Set (End K V)} [IsLocalRing O]
namespace Formalism.L2.NCov
theorem _root_.solution (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) {t : End K V} (ht : t ∈ Algebra.adjoin O S)
    (χ : Algebra.adjoin O S → K) : W _ χ ≤ (W _ χ).comap t := by
  intro x hx
  refine (Submodule.mem_iInf _).2 fun u => ?_
  exact mapsTo_maxGenEigenspace_of_comm (commute_adjoin hS u.2 ht) (χ u) ((Submodule.mem_iInf _).1 hx u)
end Formalism.L2.NCov
