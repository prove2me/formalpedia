-- Prove2me | solution 1 for GlobalTheory.BCT.Peel.trOn_levOp_cross
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:24.314837+00:00
-- url     : https://prove2.me/submissions/728e8f03-dcaa-4b89-a4c4-02c36671732b

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_e9.hex_10.Thm_GlobalTheory_BCT_LevOpTmul_levOp_apply
import Theorems.hex_d4.hex_bc.Thm_GlobalTheory_BCT_Peel_exists_split
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_BCT_Peel_levOp_nat
import Theorems.hex_78.hex_21.Thm_GlobalTheory_BCT_Peel_levOp_split
import Theorems.hex_4d.hex_bc.Thm_GlobalTheory_BCT_Peel_trOn_cross
import Theorems.hex_76.hex_b6.Thm_GlobalTheory_BCT_Peel_trOn_map
import Theorems.hex_78.hex_26.Thm_GlobalTheory_TwTrLin_levOp_mapsTo
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_TwTrLin_mem_fixed_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (ι : H →* G) (r : G →* H) (hr : ∀ h, r (ι h) = h) (hc : ∀ x ∈ r.ker, ∀ h, Commute x (ι h))
  {U : Subgroup G} {K : Subgroup H} (hK1 : ∀ k ∈ K, ι k ∈ U) (hK2 : ∀ k ∈ U, r k ∈ K)
include hr hc hK1 hK2
theorem solution (ρ : Representation ℂ G V) (X : Submodule ℂ V) (hX : ∀ g, ∀ v ∈ X, ρ g v ∈ X)
    (σ : Representation ℂ H W) [σ.IsIrreducible] (hiso : X ≤ LocUniq.isoPart σ (ρ.comp ι))
    (U₀ : Subgroup G) (K₀ : Subgroup H) (h0 : K.relIndex K₀ ≠ 0)
    (F F' : G → ℂ) (a a' : H → ℂ) (b : r.ker → ℂ) (hF : ∀ h (x : r.ker), F (ι h * x) = a h * b x)
    (hF' : ∀ h (x : r.ker), F' (ι h * x) = a' h * b x)
    (hFr : ∀ k ∈ U, ∀ x, F (x * k) = F x) (hFr' : ∀ k ∈ U, ∀ x, F' (x * k) = F' x)
    (hai : ∀ k ∈ K, ∀ x, a (k * x) = a x ∧ a (x * k) = a x) (hai' : ∀ k ∈ K, ∀ x, a' (k * x) = a' x ∧ a' (x * k) = a' x)
    (hbi : ∀ k ∈ U.subgroupOf r.ker, ∀ x, b (k * x) = b x ∧ b (x * k) = b x)
    (ha : {q : H ⧸ K | a q.out ≠ 0}.Finite) (ha' : {q : H ⧸ K | a' q.out ≠ 0}.Finite)
    (hb : {q : r.ker ⧸ U.subgroupOf r.ker | b q.out ≠ 0}.Finite) :
    trOn (X ⊓ fixed ρ U) (levOp ρ U₀ U F LinearMap.id) * twTr σ K₀ K a' LinearMap.id =
      twTr σ K₀ K a LinearMap.id * trOn (X ⊓ fixed ρ U) (levOp ρ U₀ U F' LinearMap.id) := by
  let L := U.subgroupOf r.ker
  let ρR : Representation ℂ r.ker V := ρ.comp r.ker.subtype
  let ρH : Representation ℂ H V := ρ.comp ι
  have hcomm : ∀ (h : H) (x : r.ker) v, ρH h (ρR x v) = ρR x (ρH h v) := fun h x v => by
    change (ρ (ι h) * ρ x) v = (ρ x * ρ (ι h)) v
    rw [← map_mul, ← map_mul, (hc _ x.2 h).eq]
  let X' : Submodule ℂ V := X ⊓ fixed ρR L
  have hX' : ∀ h, X' ≤ X'.comap (ρH h) := fun h v hv => by
    refine ⟨hX _ _ hv.1, (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).2 fun k hk => ?_⟩
    rw [← hcomm, (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).1 hv.2 k hk]
  let τ : Representation ℂ H X' := ρH.subrepresentation X' hX'
  let j : τ.IntertwiningMap ρH := ⟨X'.subtype, fun _ => rfl⟩
  let c : ℂ := ((U.relIndex U₀ : ℕ) : ℂ)⁻¹ * (K.relIndex K₀ : ℕ)
  let B₀ : V →ₗ[ℂ] V := c • levOp ρR L L b LinearMap.id
  have hB₀ : ∀ v ∈ X', B₀ v ∈ X' := fun v hv => by
    refine X'.smul_mem c ⟨?_, GlobalTheory.TwTrLin.levOp_mapsTo ρR L L _ b hb (fun k hk x => (hbi k hk x).1)
      (fun k hk x => (hbi k hk x).2) (fun _ h => h) v hv.2⟩
    rw [LevOpTmul.levOp_apply _ _ _ b _ hb.toFinset (fun q hq => by simpa using hq)]
    exact X.smul_mem _ (X.sum_mem fun q _ => X.smul_mem _ (hX _ _ hv.1))
  let B : τ.IntertwiningMap τ := ⟨B₀.restrict hB₀, fun h => LinearMap.ext fun v => Subtype.ext (by
    change c • levOp ρR L L b LinearMap.id (ρH h v.1) = ρH h (c • levOp ρR L L b LinearMap.id v.1)
    rw [map_smul, levOp_nat ρR ρR (ρH h) (hcomm h) L L b hb])⟩
  have hY : X ⊓ fixed ρ U = (fixed τ K).map X'.subtype := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).1 h2
      exact ⟨⟨v, h1, (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).2 fun k hk => h3 _ hk⟩,
        (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).2 fun k hk => Subtype.ext (h3 _ (hK1 k hk)), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2.1, (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).2 fun k hk => ?_⟩
      obtain ⟨x, hx⟩ := exists_split ι r hr k
      have hxU : x ∈ L := by
        have : ι (r k) * x ∈ U := hx ▸ hk
        exact (U.mul_mem_cancel_left (hK1 _ (hK2 k hk))).1 this
      have h1 : ρ x v.1 = v.1 := (GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).1 v.2.2 x hxU
      have h2 : ρ (ι (r k)) v.1 = v.1 :=
        congrArg Subtype.val ((GlobalTheory.TwTrLin.mem_fixed_iff _ _ _).1 hv _ (hK2 k hk))
      change ρ k v.1 = v.1
      rw [hx, map_mul, Module.End.mul_apply, h1, h2]
  have key : ∀ (F : G → ℂ) (a : H → ℂ), (∀ h (x : r.ker), F (ι h * x) = a h * b x) → (∀ k ∈ U, ∀ x, F (x * k) = F x) →
      (∀ k ∈ K, ∀ x, a (x * k) = a x) → {q : H ⧸ K | a q.out ≠ 0}.Finite →
      trOn (X ⊓ fixed ρ U) (levOp ρ U₀ U F LinearMap.id) =
        trOn (fixed τ K) (levOp τ K₀ K a LinearMap.id ∘ₗ B.toLinearMap) := fun F a hF hFr har ha => by
    rw [hY]
    refine trOn_map _ X'.injective_subtype _ _ _ fun v hv => ?_
    have hv' : X'.subtype v ∈ X ⊓ fixed ρ U := hY ▸ ⟨v, hv, rfl⟩
    rw [levOp_split ι r hr hc hK1 hK2 ρ U₀ K₀ h0 F a b hF hFr har (fun k hk x => (hbi k hk x).2) ha hb _ hv'.2,
      LinearMap.comp_apply, ← levOp_nat τ ρH X'.subtype (fun _ _ => rfl) K₀ K a ha]
    rfl
  rw [key F a hF hFr (fun k hk x => (hai k hk x).2) ha, key F' a' hF' hFr' (fun k hk x => (hai' k hk x).2) ha']
  exact trOn_cross σ τ ρH j X'.injective_subtype (fun x => hiso x.2.1) K B _ _ _ _
    (GlobalTheory.TwTrLin.levOp_mapsTo σ K₀ K _ a ha (fun k hk x => (hai k hk x).1) (fun k hk x => (hai k hk x).2) fun _ h => h)
    (GlobalTheory.TwTrLin.levOp_mapsTo σ K₀ K _ a' ha' (fun k hk x => (hai' k hk x).1) (fun k hk x => (hai' k hk x).2)
      fun _ h => h)
    (fun s w => levOp_nat σ τ s.toLinearMap (fun h w => LinearMap.congr_fun (s.isIntertwining' h) w) K₀ K a ha w)
    (fun s w => levOp_nat σ τ s.toLinearMap (fun h w => LinearMap.congr_fun (s.isIntertwining' h) w) K₀ K a' ha' w)
