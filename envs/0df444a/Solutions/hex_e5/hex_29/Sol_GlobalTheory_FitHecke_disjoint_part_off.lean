-- Prove2me | solution 1 for GlobalTheory.FitHecke.disjoint_part_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:38:53.443484+00:00
-- url     : https://prove2.me/submissions/59064d6e-6d04-4015-9408-b148651bc51c

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_6f.Thm_Formalism_L2_NCov_iSupIndep_alt
import Theorems.hex_ec.hex_8e.Thm_Formalism_L2_NCov_pt_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
open Formalism.L2.NCov Module Module.End
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O] {S : Set (End K V)}
namespace GlobalTheory.FitHecke
theorem _root_.solution (hinj : Function.Injective (algebraMap O K)) (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    (𝔪 : Ideal (Algebra.adjoin O S)) :
    Disjoint (part (Algebra.adjoin O S) 𝔪) (off (Algebra.adjoin O S) 𝔪) :=
  ((iSupIndep_alt (O := O) hS).comp (pt_injective hinj)).disjoint_biSup_biSup
    (s := {ψ | cls ψ = 𝔪}) (t := {ψ | cls ψ ≠ 𝔪}) (Set.disjoint_left.2 fun _ h h' => h' h)
end GlobalTheory.FitHecke
