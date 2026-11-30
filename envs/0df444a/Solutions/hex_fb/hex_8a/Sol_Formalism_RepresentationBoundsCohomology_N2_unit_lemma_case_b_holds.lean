-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.unit_lemma_case_b_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:38:15.887535+00:00
-- url     : https://prove2.me/submissions/980e0a40-652c-4766-a9b5-9124ef240d54

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Theorems.hex_92.hex_ac.Thm_Formalism_LIFT_lift_WBTail


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatWB := by
  intro ℓ _ A _ _ G D _ _ _ _ P s H hs h2 hv hK
  let Bs : Formalism.LIFT.Base ℓ A :=
    { φA := AlgHom.id _ _, γA := G.γ, X := G.X, Q := 1, u := G.u
      comm := fun _ => rfl
      φX := by simp
      γX := G.γX
      γQ := ⟨0, by simp, by simp⟩ }
  let W (N : Submodule A D) (hN : ∀ x ∈ N, ∃ x' ∈ N, P.γ x - x = G.X • x') : Formalism.LIFT.WD Bs 0 D :=
    { N := N, φ := LinearMap.id, γ := P.γ
      φ_smul := fun _ _ => rfl
      γ_smul := P.γ_smul
      comm := fun _ => rfl
      X_inj := P.X_inj
      Q_bij := by
        have : (fun x : D => (1 : A) • x) = id := by funext x; simp
        show Function.Bijective (fun x : D => (1 : A) • x)
        rw [this]; exact Function.bijective_id
      φ_N := fun x hx => by simpa using hx
      γ_N := hN }
  let f : Formalism.LIFT.Hom (W P.N' P.γ_N') (W P.N P.γ_N) :=
    { f := LinearMap.id, φ_comm := fun _ => rfl, γ_comm := fun _ => rfl, N_le := fun x hx => P.le hx }
  have key := Formalism.LIFT.lift_WBTail ℓ A Bs 0 D D (W P.N' P.γ_N') (W P.N P.γ_N) f s H hs h2 hv
    (fun n hn => ⟨G.X ^ H • n, hK n hn, rfl⟩)
  intro n hn
  obtain ⟨n₁, hn₁, h⟩ := key n hn
  have h' : n₁ = ((ℓ : ℤ_[ℓ]) ^ eWB ℓ H s) • n := h
  have e : ((ℓ : ℤ_[ℓ]) ^ eWB ℓ H s) • n = ((ℓ : A) ^ eWB ℓ H s) • n := by
    rw [← algebraMap_smul A ((ℓ : ℤ_[ℓ]) ^ eWB ℓ H s) n, map_pow, map_natCast]
  rw [← e, ← h']
  exact hn₁
end Formalism.RepresentationBoundsCohomology.N2
