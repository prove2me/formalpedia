-- Prove2me | solution 1 for UnitaryThetaMoves.exists_norm_eq_one_scaledMap_eq_of_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:21.737241+00:00
-- url     : https://prove2.me/submissions/d67757b9-07cf-424f-aa88-9bf26c0ec192

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_c9.hex_a1.Thm_UnitaryThetaMoves_hn_of_idx
import Theorems.hex_7d.hex_6e.Thm_UnitaryThetaMoves_idxExp_eq
import Theorems.hex_2a.hex_aa.Thm_UnitaryThetaMoves_relIndexFormula
import Theorems.hex_a9.hex_02.Thm_UnitaryThetaMoves_exists_norm_eq_one_scaledMap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
namespace UnitaryThetaMoves
theorem _root_.solution {V : Type*} [Fintype V] (OV KV : V → Type) [∀ v, CommRing (OV v)] [∀ v, IsDomain (OV v)]
    [∀ v, IsDiscreteValuationRing (OV v)] [∀ v, Field (KV v)] [∀ v, Algebra (OV v) (KV v)]
    [∀ v, IsFractionRing (OV v) (KV v)] (ϖ : ∀ v, OV v) (hϖ : ∀ v, Irreducible (ϖ v))
    (χ : Γ →* Cˣ) (H : Subgroup Γ) (hχH : ∀ h ∈ H, χ h = 1) (M₀ M₀' : ℕ)
    (k : ∀ v, GL (Fin (2 * M₀)) (KV v)) (k' : ∀ v, GL (Fin (2 * M₀')) (KV v)) (a a' : V → ℤ)
    (wv wv' : ∀ v, (OV v)ˣ)
    (hdk : ∀ v, (k v : Matrix (Fin (2 * M₀)) (Fin (2 * M₀)) (KV v)).det =
      algebraMap (OV v) (KV v) (ϖ v) ^ a v * algebraMap (OV v) (KV v) (wv v : OV v))
    (hdk' : ∀ v, (k' v : Matrix (Fin (2 * M₀')) (Fin (2 * M₀')) (KV v)).det =
      algebraMap (OV v) (KV v) (ϖ v) ^ a' v * algebraMap (OV v) (KV v) (wv' v : OV v))
    (hle : ∀ v, matLat (OV v) (KV v) (2 * M₀) (2 * M₀') ≤ movLat (OV v) (KV v) (k v) (k' v))
    (t : V → Γ) (dg dg' dg₁ dg₂ u u' : Γ) (hu : u ∈ H) (hu' : u' ∈ H)
    (hk : dg₁ = dg * (∏ v, t v ^ a v) * u) (hk' : dg₂ = dg' * (∏ v, t v ^ a' v) * u')
    (hQ : ∀ v, ((Nat.card (IsLocalRing.ResidueField (OV v)) : ℕ) : C) ≠ 0)
    (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖((Nat.card (IsLocalRing.ResidueField (OV v)) : ℕ) : C)‖)
    (s : C) (hs : s * s = ((∏ v, (matLat (OV v) (KV v) (2 * M₀) (2 * M₀')).relIndex
      (movLat (OV v) (KV v) (k v) (k' v)) : ℕ) : C))
    {F M : Type*} [AddCommGroup F] [Module C F] [AddCommGroup M] [Module C M]
    (ΞTh : F →ₗ[C] M) (oneYP : F) (ThY : M) (hvac : MapsToUpToSign ΞTh oneYP ThY s) :
    ∃ κ : C, ‖κ‖ = 1 ∧ xiNat χ M₀ M₀' dg₁ dg₂ ΞTh oneYP = κ • eNat χ M₀ M₀' dg dg' ThY := by
  have hR := fun v => relIndexFormula (OV v) (KV v) (ϖ v) (hϖ v) _ rfl (2 * M₀) (2 * M₀') (k v) (k' v)
    (a v) (a' v) (wv v) (wv' v) (hdk v) (hdk' v) (hle v)
  refine exists_norm_eq_one_scaledMap_eq χ H hχH M₀ M₀' t (fun v => Nat.card (IsLocalRing.ResidueField (OV v)))
    a a' dg dg' dg₁ dg₂ u u' hu hu' hk hk' hQ ht _ ?_ s hs ΞTh oneYP ThY hvac
  refine hn_of_idx M₀ M₀' _ a a' _ (fun v => ?_) (fun v => ?_)
  · rw [idxExp_eq]
    exact (hR v).1
  · rw [idxExp_eq]
    exact (hR v).2
end UnitaryThetaMoves
