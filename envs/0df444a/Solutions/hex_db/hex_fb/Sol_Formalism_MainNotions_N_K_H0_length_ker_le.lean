-- Prove2me | solution 1 for Formalism.MainNotions.N.K.H0.length_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:49:44.221271+00:00
-- url     : https://prove2.me/submissions/067c5a21-7f1b-4463-8818-b06414cb5e36

import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_0f.hex_1d.Def_Formalism_AdmissibleDesigns_KernelLengthHigherColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.H0
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.NG Formalism.BasicNotions Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
namespace Formalism.MainNotions.N.K.H0
theorem _root_.solution {O G M M' : Type} [CommRing O] [Group G] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    (S : Submodule O M) (ρ' : Representation O G M') (f : M →ₗ[O] M') (hf : Function.Injective f)
    (h : ∀ m ∈ S, ∀ g, ρ' g (f m) = f m) :
    Module.length O ↥S ≤ Module.length O ↥(Representation.invariants ρ') := by
  let φ : S →ₗ[O] ↥(Representation.invariants ρ') :=
    LinearMap.codRestrict (Representation.invariants ρ') (f ∘ₗ S.subtype)
      (fun m => (Representation.mem_invariants ρ' _).2 fun g => h m m.2 g)
  exact Module.length_le_of_injective φ
    (fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)))
end Formalism.MainNotions.N.K.H0
