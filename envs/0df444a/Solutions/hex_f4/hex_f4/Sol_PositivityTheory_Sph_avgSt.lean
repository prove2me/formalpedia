-- Prove2me | solution 1 for PositivityTheory.Sph.avgSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:12:42.62424+00:00
-- url     : https://prove2.me/submissions/a14be6b2-1e84-4362-bc84-e3a5ae47adfa

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
import Theorems.hex_6c.hex_12.Thm_PositivityTheory_Sph_avgQ_le
import Theorems.hex_bc.hex_b7.Thm_PositivityTheory_Sph_avgQ_mul
import Theorems.hex_6c.hex_00.Thm_PositivityTheory_Sph_avgQ_add
import Theorems.hex_d1.hex_34.Thm_PositivityTheory_Sph_avgQ_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
namespace PositivityTheory.Sph
theorem _root_.solution : AvgSt := by
  classical
  intro G S _ _ _ K V ω l₀ hV h1 hmul hst
  let f : S → K → ℂ := fun φ x => l₀ (ω x φ)
  have hfe : ∀ φ (x : K), f φ x = l₀ (ω x φ) := fun _ _ => rfl
  have hinvH : ∀ φ ∈ V, ∀ H : Subgroup G, (∀ k ∈ H, ω k φ = φ) → ∀ (x : K), ∀ h ∈ H.subgroupOf K, f φ (x * h) = f φ x :=
    fun φ hφ H hH x h hh => by
      rw [hfe, hfe, Subgroup.coe_mul, hmul x x.2 h h.2 φ hφ, hH h (Subgroup.mem_subgroupOf.1 hh)]
  choose Hc hHcK hHc0 hHcfix using hst
  have fin1 : ∀ φ (hφ : φ ∈ V), ((Hc φ hφ).subgroupOf K).FiniteIndex := fun φ hφ => ⟨hHc0 φ hφ⟩
  let N : ∀ φ, φ ∈ V → Subgroup K := fun φ hφ => ((Hc φ hφ).subgroupOf K).normalCore
  have hNn : ∀ φ hφ, (N φ hφ).Normal := fun φ hφ => Subgroup.normalCore_normal _
  have hN0 : ∀ φ hφ, (N φ hφ).index ≠ 0 := fun φ hφ => by
    haveI := fin1 φ hφ
    exact (Subgroup.finiteIndex_normalCore _).index_ne_zero
  have hNinv : ∀ φ hφ, ∀ (x : K), ∀ h ∈ N φ hφ, f φ (x * h) = f φ x := fun φ hφ x h hh =>
    hinvH φ hφ _ (hHcfix φ hφ) x h (Subgroup.normalCore_le _ hh)

  have key : ∀ φ (hφ : φ ∈ V) (H' : Subgroup K), H'.index ≠ 0 → (∀ (x : K), ∀ h ∈ H', f φ (x * h) = f φ x) →
      avgQ H' (f φ) = avgQ (N φ hφ) (f φ) := fun φ hφ H' h0 hH' => by
    have hM := Subgroup.index_inf_ne_zero h0 (hN0 φ hφ)
    rw [← avgQ_le inf_le_left hM hH', avgQ_le inf_le_right hM (hNinv φ hφ)]
  let lamF : S → ℂ := fun φ => if hφ : φ ∈ V then avgQ (N φ hφ) (f φ) else 0
  have hlamF : ∀ φ (hφ : φ ∈ V), lamF φ = avgQ (N φ hφ) (f φ) := fun φ hφ => dif_pos hφ
  let lamV : V →ₗ[ℂ] ℂ :=
    { toFun := fun φ => lamF φ
      map_add' := fun φ ψ => by
        have hφ := φ.2
        have hψ := ψ.2
        have hs := V.add_mem hφ hψ
        have h0 := Subgroup.index_inf_ne_zero (hN0 _ hφ) (hN0 _ hψ)
        change lamF (φ.1 + ψ.1) = lamF φ.1 + lamF ψ.1
        have e : f (φ.1 + ψ.1) = fun x => f φ.1 x + f ψ.1 x := funext fun x => by rw [hfe, hfe, hfe, map_add, map_add]
        rw [hlamF _ hs, hlamF _ hφ, hlamF _ hψ, ← key _ hs _ h0 (fun x h hh => by
            rw [e]; exact congrArg₂ (· + ·) (hNinv _ hφ x h hh.1) (hNinv _ hψ x h hh.2)),
          ← key _ hφ _ h0 (fun x h hh => hNinv _ hφ x h hh.1), ← key _ hψ _ h0 (fun x h hh => hNinv _ hψ x h hh.2), e,
          avgQ_add h0]
      map_smul' := fun c φ => by
        have hφ := φ.2
        have hs := V.smul_mem c hφ
        change lamF (c • φ.1) = c • lamF φ.1
        have e : f (c • φ.1) = fun x => c * f φ.1 x := funext fun x => by rw [hfe, hfe, map_smul, map_smul, smul_eq_mul]
        rw [hlamF _ hs, hlamF _ hφ, ← key _ hs _ (hN0 _ hφ) (fun x h hh => by rw [e]; exact congrArg (c * ·) (hNinv _ hφ x h hh)),
          e, avgQ_smul, smul_eq_mul] }
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hπ' : ∀ φ (hφ : φ ∈ V), π φ = ⟨φ, hφ⟩ := fun φ hφ => LinearMap.congr_fun hπ ⟨φ, hφ⟩
  have hlam : ∀ φ (hφ : φ ∈ V), (lamV ∘ₗ π) φ = avgQ (N φ hφ) (f φ) := fun φ hφ => by
    rw [LinearMap.comp_apply, hπ' φ hφ]
    exact hlamF φ hφ
  refine ⟨lamV ∘ₗ π, fun k hk φ hφ => ?_, fun φ hφ H hHK hH0 hH => ?_⟩
  · have hψ := hV k hk φ hφ
    haveI := hNn φ hφ
    haveI := hNn _ hψ
    have h0 := Subgroup.index_inf_ne_zero (hN0 _ hφ) (hN0 _ hψ)
    have e : f (ω k φ) = fun x => f φ (x * ⟨k, hk⟩) := funext fun x => by
      rw [hfe, hfe, Subgroup.coe_mul, hmul x x.2 k hk φ hφ]
    rw [hlam _ hψ, hlam _ hφ, ← key _ hψ _ h0 (fun x h hh => hNinv _ hψ x h hh.2),
      ← key _ hφ _ h0 (fun x h hh => hNinv _ hφ x h hh.1), e]
    exact avgQ_mul (N := N φ hφ ⊓ N (ω k φ) hψ) (fun x h hh => hNinv _ hφ x h hh.1) _
  · rw [hlam φ hφ, ← key φ hφ (H.subgroupOf K) hH0 (hinvH φ hφ H hH)]
    rfl
end PositivityTheory.Sph
