-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.inv_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:20.206002+00:00
-- url     : https://prove2.me/submissions/5f14a8f9-6ebc-47cf-936a-b91bc7574363

import Definitions.hex_e2.hex_20.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneInvariants
import Definitions.hex_44.hex_bf.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_CompositionCaseA
import Definitions.hex_ed.hex_6a.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_WachInvariantsHolds
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution {O A A₀ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A₀]
    [Algebra O A₀] {S : HidaSetting O A} {B : Base O A₀} {Δ : Type} [Group Δ] [Fintype Δ]
    [MulSemiringAction Δ A] {IB : InvBase S B Δ} {ι : Type} {pr : Equiv.Perm ι} {D₁ D₂ : Type}
    [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
    [AddCommGroup D₂] [Module A D₂] [Module O D₂] [IsScalarTower O A D₂]
    {W₁ : NData S ι pr D₁} {W₂ : NData S ι pr D₂} (F : NHom W₁ W₂)
    {ρ₁ : ι → Δ →* Module.End O D₁} {ρ₂ : ι → Δ →* Module.End O D₂} {M₀ : ℕ} {D₁' D₂' : Type}
    [AddCommGroup D₁'] [Module A₀ D₁'] [Module O D₁'] [IsScalarTower O A₀ D₁']
    [AddCommGroup D₂'] [Module A₀ D₂'] [Module O D₂'] [IsScalarTower O A₀ D₂']
    {V₁ : WachMod B M₀ D₁'} {V₂ : WachMod B M₀ D₂'}
    (J₁ : InvMod IB W₁ ρ₁ V₁) (J₂ : InvMod IB W₂ ρ₂ V₂) (c₁ : J₁.Compat) (c₂ : J₂.Compat)
    (hF : ∀ i d x, F.f i (ρ₁ i d x) = ρ₂ i d (F.f i x)) :
    ∃ G : Hom V₁ V₂, ∀ x i, J₂.j (G.f x) i = F.f i (J₁.j x i) := by
  have hex : ∀ x, ∃ x', J₂.j x' = fun i => F.f i (J₁.j x i) := fun x =>
    (J₂.j_range _).1 (fun i d => by rw [← hF, (J₁.j_range _).2 ⟨x, rfl⟩ i d])
  choose f hf using hex
  have hf' : ∀ x i, J₂.j (f x) i = F.f i (J₁.j x i) := fun x i => congrFun (hf x) i
  refine ⟨{ f := { toFun := f
                   map_add' := ?_
                   map_smul' := ?_ }
            φ_comm := ?_
            γ_comm := ?_
            N_le := ?_ }, hf'⟩
  · intro a b
    apply J₂.j_inj
    funext i
    rw [map_add, Pi.add_apply, hf', hf', hf', map_add, Pi.add_apply, map_add]
  · intro a x
    apply J₂.j_inj
    funext i
    rw [RingHom.id_apply, J₂.j_smul, hf', hf', J₁.j_smul, map_smul]
  · intro x
    apply J₂.j_inj
    funext i
    show J₂.j (f (V₁.φ x)) i = J₂.j (V₂.φ (f x)) i
    rw [hf', c₁.1, c₂.1, hf', F.φ_comm]
  · intro x
    apply J₂.j_inj
    funext i
    show J₂.j (f (V₁.γ x)) i = J₂.j (V₂.γ (f x)) i
    rw [hf', c₁.2, c₂.2, hf', F.γ_comm]
  · intro x hx
    refine (J₂.j_N _).2 fun i => ?_
    show J₂.j (f x) i ∈ W₂.N i
    rw [hf']
    exact F.N_le i _ ((J₁.j_N x).1 hx i)
end Formalism.RepresentationBoundsCohomology.JN
