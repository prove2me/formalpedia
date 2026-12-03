-- Prove2me | solution 1 for Formalism.L2.Col.card_comap_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:32:50.609342+00:00
-- url     : https://prove2.me/submissions/7e0109e8-e8bd-465a-bead-d777939fa7d7

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 E) M] (p : Submodule (𝓞 E) M)
    (W : Submodule (𝓞 E) (M ⧸ p)) : Nat.card (W.comap p.mkQ) = Nat.card p * Nat.card W := by
  set K := W.comap p.mkQ with hK
  have hpK : p ≤ K := by
    intro x hx
    rw [hK, Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).mpr hx]
    exact W.zero_mem
  let f : K →ₗ[𝓞 E] W := p.mkQ.restrict (p := K) (q := W) (by intro x hx; exact hx)
  have hf : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective p w
    exact ⟨⟨m, hw⟩, rfl⟩
  have hker : LinearMap.ker f = p.comap K.subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
      ← Submodule.Quotient.mk_eq_zero p (x := x)]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f),
    Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, hker,
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe hpK).toEquiv]
end Formalism.L2.Col
