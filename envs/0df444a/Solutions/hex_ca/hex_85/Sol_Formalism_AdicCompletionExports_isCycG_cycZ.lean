-- Prove2me | solution 1 for Formalism.AdicCompletionExports.isCycG_cycZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:16:19.663149+00:00
-- url     : https://prove2.me/submissions/4e8c9249-7545-4cf6-890b-c58f419ea882

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.RepresentationBoundsCohomology.ringDataObjects (AbsIrr BlockDiagonalIrreducibleAt)
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
open Formalism Formalism.AdicCompletionExports
namespace Formalism.AdicCompletionExports
theorem _root_.solution (l : ℕ) [Fact l.Prime] (Ek Ω O : Type) [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω]
    [IsAlgClosure Ek Ω] [CommRing O] (f : ℤ_[l] →+* O) :
    IsCycG l ((Units.map f.toMonoidHom).comp (ReciprocityTheory.Gal.cycZ (F := Ek) (Ω := Ω) l)) := by
  intro g n ζ hζ
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed Ek
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Ek Ω).injective
  have : NeZero ((l : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero⟩
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hspec := cyclotomicCharacter.spec (L := Ω) l (MulSemiringAction.toRingAut (Ω ≃ₐ[Ek] Ω) Ω g) ζ hζ
  set x : ℤ_[l] := ((ReciprocityTheory.Gal.cycZ (F := Ek) (Ω := Ω) l g : ℤ_[l]ˣ) : ℤ_[l]) with hx
  refine ⟨(PadicInt.toZModPow n x).val, hspec, ?_⟩
  have h2 : x - (((PadicInt.toZModPow n x).val : ℕ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [Ideal.mem_span_singleton] at h2 ⊢
  obtain ⟨y, hy⟩ := h2
  refine ⟨f y, ?_⟩
  have h3 := congrArg f hy
  rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at h3
  exact h3
end Formalism.AdicCompletionExports
