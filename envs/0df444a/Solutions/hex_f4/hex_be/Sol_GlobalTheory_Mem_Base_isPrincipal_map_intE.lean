-- Prove2me | solution 1 for GlobalTheory.Mem.Base.isPrincipal_map_intE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:15.256578+00:00
-- url     : https://prove2.me/submissions/d9b2df34-4948-4088-87ab-85b13858d2fb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
open GlobalTheory.Mem.Base
variable (B : Base)
namespace GlobalTheory.Mem.Base
theorem _root_.solution (𝔞 : Ideal (𝓞 B.host.E)) : (𝔞.map B.intE).IsPrincipal := by
  obtain ⟨β, hβ⟩ := B.capit 𝔞
  have hinj : Function.Injective (Algebra.linearMap (𝓞 B.Ks) B.Ks) := RingOfIntegers.coe_injective
  have hmap : Submodule.map (Algebra.linearMap (𝓞 B.Ks) B.Ks) (𝔞.map B.intE) = Submodule.span (𝓞 B.Ks) {β} := by
    rw [hβ, Ideal.map, Ideal.span, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨_, ⟨a, ha, rfl⟩, Subtype.ext hx.symm⟩
  obtain ⟨b, -, hb⟩ : β ∈ Submodule.map (Algebra.linearMap (𝓞 B.Ks) B.Ks) (𝔞.map B.intE) :=
    hmap ▸ Submodule.mem_span_singleton_self β
  refine ⟨b, Submodule.map_injective_of_injective hinj ?_⟩
  rw [hmap, Submodule.map_span, Set.image_singleton, hb]
end GlobalTheory.Mem.Base
