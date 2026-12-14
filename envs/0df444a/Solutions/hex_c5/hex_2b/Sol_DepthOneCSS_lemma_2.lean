-- Prove2me | solution 1 for DepthOneCSS.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:03:56.93979+00:00
-- url     : https://prove2.me/submissions/e25eabf6-7f2b-4c9f-b131-770b89b452de

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_c52b5eb5

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (x : BVec ι) :
    x ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ x = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · refine ⟨?_, ?_⟩
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct_single] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [single_dotProduct] using this
  · intro x y h
    simpa [dotProduct_comm] using h

lemma add_self_bvec (g : BVec ι) : g + g = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (g i)

lemma pauliX_mulVec (g : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX g *ᵥ ψ) x = ψ (x + g) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  have hgg : g + g = 0 := add_self_bvec g
  have : ∀ y : BVec ι, (x = y + g) ↔ (y = x + g) := by
    intro y
    constructor
    · intro h; rw [h, add_assoc, hgg, add_zero]
    · intro h; rw [h, add_assoc, hgg, add_zero]
  simp_rw [this]
  simp

lemma pauliZ_mulVec (h : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ h *ᵥ ψ) x = (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- The functions supported on `Z` and invariant under translations by `X`. -/
def space (X Z : Submodule (ZMod 2) (BVec ι)) : Submodule ℂ (Vec ι) where
  carrier := {ψ | (∀ x, x ∉ Z → ψ x = 0) ∧ (∀ g ∈ X, ∀ x, ψ (x + g) = ψ x)}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
    · simp [ha.1 x hx, hb.1 x hx]
    · simp [ha.2 g hg x, hb.2 g hg x]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := by
    intro c a ha
    refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
    · simp [ha.1 x hx]
    · simp [ha.2 g hg x]

lemma mem_space (X Z : Submodule (ZMod 2) (BVec ι)) (ψ : Vec ι) :
    ψ ∈ space X Z ↔ (∀ x, x ∉ Z → ψ x = 0) ∧ (∀ g ∈ X, ∀ x, ψ (x + g) = ψ x) := Iff.rfl

lemma codeSpace_eq_space (C : CSSCode ι) : codeSpace C = space C.SX (perp C.SZ) := by
  ext ψ
  rw [mem_codeSpace, mem_space]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
    · rw [mem_perp] at hx
      push_neg at hx
      obtain ⟨h, hh, hne⟩ := hx
      have h1 : h ⬝ᵥ x = 1 := by
        have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact this _ hne
      have := congrFun (hZ h hh) x
      rw [pauliZ_mulVec, h1] at this
      have h2 : ((1 : ZMod 2)).val = 1 := rfl
      rw [h2, pow_one] at this
      linear_combination -this / 2
    · rw [← pauliX_mulVec g ψ x, hX g hg]
  · rintro ⟨hZ, hX⟩
    refine ⟨fun g hg => ?_, fun h hh => ?_⟩
    · funext x
      rw [pauliX_mulVec, hX g hg x]
    · funext x
      rw [pauliZ_mulVec]
      by_cases hx : x ∈ perp C.SZ
      · rw [(mem_perp _ x).1 hx h hh]
        simp
      · rw [hZ x hx, mul_zero]

lemma space_eq_iff {X Z X' Z' : Submodule (ZMod 2) (BVec ι)} (h : X ≤ Z) (h' : X' ≤ Z') :
    space X Z = space X' Z' ↔ X = X' ∧ Z = Z' := by
  classical
  constructor
  · intro heq
    -- indicator functions
    have key : ∀ {X Z X' Z' : Submodule (ZMod 2) (BVec ι)}, X ≤ Z → X' ≤ Z' →
        space X Z = space X' Z' → X' ≤ X ∧ Z ≤ Z' := by
      intro X Z X' Z' h h' heq
      let iX : Vec ι := fun x => if x ∈ X then 1 else 0
      let iZ : Vec ι := fun x => if x ∈ Z then 1 else 0
      have hiX : iX ∈ space X Z := by
        refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
        · have : x ∉ X := fun h'' => hx (h h'')
          simp [iX, this]
        · have : x + g ∈ X ↔ x ∈ X := by
            constructor
            · intro h1
              have : x = (x + g) - g := by abel
              rw [this]; exact Submodule.sub_mem _ h1 hg
            · intro h1; exact Submodule.add_mem _ h1 hg
          simp only [iX, this]
      have hiZ : iZ ∈ space X Z := by
        refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
        · simp [iZ, hx]
        · have hg' : g ∈ Z := h hg
          have : x + g ∈ Z ↔ x ∈ Z := by
            constructor
            · intro h1
              have : x = (x + g) - g := by abel
              rw [this]; exact Submodule.sub_mem _ h1 hg'
            · intro h1; exact Submodule.add_mem _ h1 hg'
          simp only [iZ, this]
      rw [heq] at hiX hiZ
      refine ⟨fun g hg => ?_, fun z hz => ?_⟩
      · have h0 := hiX.2 g hg 0
        simp only [iX, zero_add, Submodule.zero_mem, if_true] at h0
        by_contra hg'
        rw [if_neg hg'] at h0
        exact zero_ne_one h0
      · by_contra hz'
        have := hiZ.1 z hz'
        simp [iZ, hz] at this
    obtain ⟨a1, a2⟩ := key h h' heq
    obtain ⟨b1, b2⟩ := key h' h heq.symm
    exact ⟨le_antisymm b1 a1, le_antisymm a2 b2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma permOp_mulVec (f : BVec ι → BVec ι) (hf : ∀ x, f (f x) = x) (ψ : Vec ι) (x : BVec ι) :
    (permOp f *ᵥ ψ) x = ψ (f x) := by
  simp only [permOp, mulVec, dotProduct, Matrix.of_apply]
  have : ∀ y : BVec ι, (x = f y) ↔ (y = f x) := by
    intro y
    constructor
    · intro h; rw [h, hf]
    · intro h; rw [h, hf]
  simp_rw [this]
  simp

lemma space_map_perm (f : BVec ι →ₗ[ZMod 2] BVec ι) (hf : ∀ x, f (f x) = x)
    (X Z : Submodule (ZMod 2) (BVec ι)) :
    (space X Z).map (permOp f).mulVecLin = space (X.map f) (Z.map f) := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [mem_space]
    simp only [Matrix.mulVecLin_apply]
    refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
    · rw [permOp_mulVec f hf]
      apply hψ.1
      intro hfx
      apply hx
      exact Submodule.mem_map.2 ⟨f x, hfx, hf x⟩
    · obtain ⟨g', hg', rfl⟩ := Submodule.mem_map.1 hg
      rw [permOp_mulVec f hf, permOp_mulVec f hf, map_add, hf, hψ.2 g' hg']
  · intro hφ
    refine ⟨fun x => φ (f x), ?_, ?_⟩
    · refine ⟨fun x hx => ?_, fun g hg x => ?_⟩
      · apply hφ.1
        intro hfx
        obtain ⟨z, hz, hfz⟩ := Submodule.mem_map.1 hfx
        apply hx
        have : z = x := by
          have := congrArg f hfz
          rwa [hf, hf] at this
        rwa [← this]
      · simp only
        rw [map_add, hφ.2 (f g) (Submodule.mem_map.2 ⟨g, hg, rfl⟩) (f x)]
    · funext x
      simp only [Matrix.mulVecLin_apply]
      rw [permOp_mulVec f hf, hf]

end General

section Split

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma inrLin_apply (u : BVec κ) : (inrLin u : BVec (σ ⊕ κ)) = joinVec 0 u := by
  funext j
  cases j <;> rfl

lemma projSeed_apply (x : BVec (σ ⊕ κ)) : projSeed x = seedPart x := rfl

lemma joinVec_parts (x : BVec (σ ⊕ κ)) : joinVec (seedPart x) (kernelPart x) = x := by
  funext j
  cases j <;> rfl

lemma joinVec_add (a b : BVec σ) (u v : BVec κ) :
    joinVec (a + b) (u + v) = joinVec a u + joinVec b v := by
  funext j
  cases j <;> rfl

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) : x ∈ prodSub A B ↔ seedPart x ∈ A ∧ kernelPart x ∈ B := by
  simp [prodSub, Submodule.mem_inf, Submodule.mem_comap, seedPart, kernelPart]
  rfl

lemma joinVec_dot (a b : BVec σ) (u v : BVec κ) :
    joinVec a u ⬝ᵥ joinVec b v = a ⬝ᵥ b + u ⬝ᵥ v := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma perp_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    perp (prodSub A B) = prodSub (perp A) (perp B) := by
  ext x
  rw [mem_perp, mem_prodSub, mem_perp, mem_perp]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun u hu => ?_⟩
    · have hm : joinVec a 0 ∈ prodSub A B := by
        rw [mem_prodSub]; exact ⟨ha, Submodule.zero_mem _⟩
      have := h _ hm
      rw [← joinVec_parts x, joinVec_dot] at this
      simpa using this
    · have hm : joinVec 0 u ∈ prodSub A B := by
        rw [mem_prodSub]; exact ⟨Submodule.zero_mem _, hu⟩
      have := h _ hm
      rw [← joinVec_parts x, joinVec_dot] at this
      simpa using this
  · rintro ⟨h1, h2⟩ y hy
    rw [mem_prodSub] at hy
    rw [← joinVec_parts x, ← joinVec_parts y, joinVec_dot, h1 _ hy.1, h2 _ hy.2, add_zero]

lemma vMap_vMap (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) : vMap N (vMap N x) = x := by
  have h1 : seedPart (vMap N x) = seedPart x := rfl
  have h2 : kernelPart (vMap N x) = kernelPart x + N *ᵥ seedPart x := rfl
  rw [vMap, h1, h2, add_assoc, add_self_bvec, add_zero, joinVec_parts]

lemma seedPart_add (x y : BVec (σ ⊕ κ)) : seedPart (x + y) = seedPart x + seedPart y := rfl
lemma seedPart_smul (c : ZMod 2) (x : BVec (σ ⊕ κ)) : seedPart (c • x) = c • seedPart x := rfl
lemma kernelPart_add (x y : BVec (σ ⊕ κ)) : kernelPart (x + y) = kernelPart x + kernelPart y := rfl
lemma kernelPart_smul (c : ZMod 2) (x : BVec (σ ⊕ κ)) :
    kernelPart (c • x) = c • kernelPart x := rfl

lemma joinVec_smul (c : ZMod 2) (a : BVec σ) (u : BVec κ) :
    joinVec (c • a) (c • u) = c • joinVec a u := by
  funext j
  cases j <;> rfl

/-- The twist as a linear map. -/
def vLin (N : Matrix κ σ (ZMod 2)) : BVec (σ ⊕ κ) →ₗ[ZMod 2] BVec (σ ⊕ κ) where
  toFun := vMap N
  map_add' := by
    intro x y
    show vMap N (x + y) = vMap N x + vMap N y
    unfold vMap
    rw [seedPart_add, kernelPart_add, mulVec_add, ← joinVec_add]
    congr 1
    abel
  map_smul' := by
    intro c x
    show vMap N (c • x) = c • vMap N x
    unfold vMap
    rw [seedPart_smul, kernelPart_smul, mulVec_smul, ← smul_add, joinVec_smul]

lemma vLin_apply (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) : vLin N x = vMap N x := rfl

lemma opV_eq (N : Matrix κ σ (ZMod 2)) : opV N = permOp (vLin N) := rfl

lemma seedPart_joinVec (a : BVec σ) (u : BVec κ) : seedPart (joinVec a u) = a := rfl
lemma kernelPart_joinVec (a : BVec σ) (u : BVec κ) : kernelPart (joinVec a u) = u := rfl

lemma vMap_joinVec (N : Matrix κ σ (ZMod 2)) (a : BVec σ) (u : BVec κ) :
    vMap N (joinVec a u) = joinVec a (u + N *ᵥ a) := rfl

lemma map_vLin_eq_iff (X : Submodule (ZMod 2) (BVec (σ ⊕ κ))) (N : Matrix κ σ (ZMod 2)) :
    X.map (vLin N) = prodSub (X.map projSeed) (X.comap inrLin) ↔
      ∀ s ∈ X.map projSeed, joinVec s (N *ᵥ s) ∈ X := by
  constructor
  · intro heq s hs
    have hm : joinVec s 0 ∈ prodSub (X.map projSeed) (X.comap inrLin) := by
      rw [mem_prodSub, seedPart_joinVec, kernelPart_joinVec]
      refine ⟨hs, ?_⟩
      rw [Submodule.mem_comap, map_zero]
      exact Submodule.zero_mem _
    rw [← heq] at hm
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hm
    have hx' : x = vMap N (joinVec s 0) := by
      rw [← hxe, vLin_apply, vMap_vMap]
    rw [hx', vMap_joinVec, zero_add] at hx
    exact hx
  · intro H
    ext y
    rw [Submodule.mem_map, mem_prodSub]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hs := H (seedPart x) (Submodule.mem_map.2 ⟨x, hx, rfl⟩)
      refine ⟨Submodule.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
      rw [Submodule.mem_comap, inrLin_apply]
      have e : joinVec 0 (kernelPart (vLin N x)) = x + joinVec (seedPart x) (N *ᵥ seedPart x) := by
        funext j
        cases j with
        | inl i =>
          show (0 : ZMod 2) = x (Sum.inl i) + x (Sum.inl i)
          rw [CharTwo.add_self_eq_zero]
        | inr q => rfl
      rw [e]
      exact Submodule.add_mem _ hx hs
    · rintro ⟨hs, hk⟩
      refine ⟨joinVec (seedPart y) (kernelPart y + N *ᵥ seedPart y), ?_, ?_⟩
      · have e : joinVec (seedPart y) (kernelPart y + N *ᵥ seedPart y) =
            joinVec 0 (kernelPart y) + joinVec (seedPart y) (N *ᵥ seedPart y) := by
          rw [← joinVec_add, zero_add]
        rw [e]
        refine Submodule.add_mem _ ?_ (H _ hs)
        rw [← inrLin_apply]
        exact hk
      · rw [vLin_apply, vMap_joinVec, add_assoc, add_self_bvec, add_zero, joinVec_parts]

lemma exists_lift (X : Submodule (ZMod 2) (BVec (σ ⊕ κ))) :
    ∃ g : (X.map projSeed) →ₗ[ZMod 2] BVec κ,
      ∀ s : X.map projSeed, joinVec (s : BVec σ) (g s) ∈ X := by
  obtain ⟨r, hr⟩ := (projSeed.submoduleMap X).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (projSeed.submoduleMap_surjective X))
  refine ⟨(LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inr) ∘ₗ X.subtype ∘ₗ r, fun s => ?_⟩
  have h1 : projSeed ((r s : BVec (σ ⊕ κ))) = s := by
    have := congrArg Subtype.val (LinearMap.congr_fun hr s)
    simpa using this
  have : joinVec (s : BVec σ)
      (((LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inr) ∘ₗ X.subtype ∘ₗ r) s) =
        (r s : BVec (σ ⊕ κ)) := by
    rw [← h1]
    exact joinVec_parts _
  rw [this]
  exact (r s).2

lemma exists_N0 (CX CZ : Submodule (ZMod 2) (BVec (σ ⊕ κ))) (h : CX ≤ CZ) :
    ∃ N₀ : Matrix κ σ (ZMod 2), (∀ s ∈ CX.map projSeed, joinVec s (N₀ *ᵥ s) ∈ CX) ∧
      (∀ s ∈ CZ.map projSeed, joinVec s (N₀ *ᵥ s) ∈ CZ) := by
  obtain ⟨gX, hgX⟩ := exists_lift CX
  obtain ⟨gZ, hgZ⟩ := exists_lift CZ
  obtain ⟨H, hH⟩ := LinearMap.exists_extend gZ
  have hPsub : CX.map projSeed ≤ CZ.map projSeed := Submodule.map_mono h
  have hHZ : ∀ (s : BVec σ) (hs : s ∈ CZ.map projSeed), H s = gZ ⟨s, hs⟩ := by
    intro s hs
    rw [← hH]
    rfl
  let E₀' : (CX.map projSeed) →ₗ[ZMod 2] BVec κ := gX - H ∘ₗ (CX.map projSeed).subtype
  have hE₀ : ∀ s, E₀' s ∈ CZ.comap inrLin := by
    intro s
    rw [Submodule.mem_comap, inrLin_apply]
    have e1 : joinVec 0 (E₀' s) = joinVec (s : BVec σ) (gX s) - joinVec (s : BVec σ) (H s) := by
      funext j
      cases j <;> simp [E₀', joinVec]
    rw [e1]
    apply Submodule.sub_mem
    · exact h (hgX s)
    · rw [hHZ s (hPsub s.2)]
      exact hgZ ⟨s, hPsub s.2⟩
  let E₀ := E₀'.codRestrict (CZ.comap inrLin) hE₀
  obtain ⟨E, hE⟩ := LinearMap.exists_extend E₀
  let F := H + (CZ.comap inrLin).subtype ∘ₗ E
  refine ⟨LinearMap.toMatrix' F, ?_, ?_⟩
  · intro s hs
    rw [LinearMap.toMatrix'_mulVec]
    have hEs : E s = E₀ ⟨s, hs⟩ := by
      rw [← hE]
      rfl
    have : F s = gX ⟨s, hs⟩ := by
      simp only [F, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [hEs]
      simp [E₀, E₀']
    rw [this]
    exact hgX ⟨s, hs⟩
  · intro s hs
    rw [LinearMap.toMatrix'_mulVec]
    have e : joinVec s (F s) = joinVec s (H s) + joinVec 0 (E s : BVec κ) := by
      rw [← joinVec_add, add_zero]
      rfl
    rw [e]
    apply Submodule.add_mem
    · rw [hHZ s hs]
      exact hgZ ⟨s, hs⟩
    · rw [← inrLin_apply]
      exact (E s).2

lemma finrank_split (X : Submodule (ZMod 2) (BVec (σ ⊕ κ))) :
    Module.finrank (ZMod 2) X = Module.finrank (ZMod 2) (X.map projSeed) +
      Module.finrank (ZMod 2) (X.comap inrLin) := by
  set f := projSeed.submoduleMap X with hf
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 (projSeed.submoduleMap_surjective X)
  rw [hr, finrank_top] at h1
  rw [← h1]
  congr 1
  symm
  let g : (X.comap inrLin) →ₗ[ZMod 2] LinearMap.ker f :=
    { toFun := fun u => ⟨⟨inrLin (u : BVec κ), u.2⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        simp only [hf, LinearMap.submoduleMap_coe_apply, ZeroMemClass.coe_zero]
        rw [inrLin_apply]
        rfl⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        apply Subtype.ext
        simp
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply Subtype.ext
        simp }
  have hinj : Function.Injective g := by
    intro u v huv
    have := congrArg (fun z : LinearMap.ker f => ((z : X) : BVec (σ ⊕ κ))) huv
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at this
    apply Subtype.ext
    funext q
    have := congrFun this (Sum.inr q)
    rw [inrLin_apply, inrLin_apply] at this
    exact this
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨y, hy⟩, hk⟩
    have hk' : seedPart y = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hk)
      have h2 : projSeed y = 0 := by simpa [hf] using this
      exact h2
    have hyu : inrLin (kernelPart y) = y := by
      rw [inrLin_apply, ← hk', joinVec_parts]
    refine ⟨⟨kernelPart y, ?_⟩, ?_⟩
    · rw [Submodule.mem_comap, hyu]
      exact hy
    · apply Subtype.ext
      apply Subtype.ext
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
      exact hyu
  exact (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).finrank_eq

end Split

end P2M_c52b5eb5

open P2M_c52b5eb5 in
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (Q : CSSCode (σ ⊕ κ)) (hQ : Q.IsValid) :
    let S : CSSCode σ := ⟨Q.SX.map projSeed, perp ((perp Q.SZ).map projSeed)⟩
    let K : CSSCode κ := ⟨Q.SX.comap inrLin, perp ((perp Q.SZ).comap inrLin)⟩
    S.IsValid ∧ K.IsValid ∧
    (∃ N₀ : Matrix κ σ (ZMod 2),
      (codeSpace Q).map (opV N₀).mulVecLin = codeSpace (S.prod K) ∧
      ∀ N : Matrix κ σ (ZMod 2),
        (codeSpace Q).map (opV N).mulVecLin = codeSpace (S.prod K) ↔
          (∀ s ∈ S.SX, (N - N₀) *ᵥ s ∈ K.SX) ∧ (∀ s ∈ perp S.SZ, (N - N₀) *ᵥ s ∈ perp K.SZ)) ∧
    Q.numLogical = S.numLogical + K.numLogical ∧
    ((codeSpace Q).map (opV (0 : Matrix κ σ (ZMod 2))).mulVecLin = codeSpace (S.prod K) ↔
      Q.SX = prodSub S.SX K.SX ∧ perp Q.SZ = prodSub (perp S.SZ) (perp K.SZ)) := by
  intro S K
  have hQ' : Q.SX ≤ perp Q.SZ := hQ
  have hSZ : perp S.SZ = (perp Q.SZ).map projSeed := perp_perp _
  have hKZ : perp K.SZ = (perp Q.SZ).comap inrLin := perp_perp _
  have hSX : S.SX = Q.SX.map projSeed := rfl
  have hKX : K.SX = Q.SX.comap inrLin := rfl
  have hSv : S.IsValid := by
    show S.SX ≤ perp S.SZ
    rw [hSZ, hSX]
    exact Submodule.map_mono hQ'
  have hKv : K.IsValid := by
    show K.SX ≤ perp K.SZ
    rw [hKZ, hKX]
    exact Submodule.comap_mono hQ'
  have hprodZ : perp (S.prod K).SZ = prodSub ((perp Q.SZ).map projSeed) ((perp Q.SZ).comap inrLin) := by
    show perp (prodSub S.SZ K.SZ) = _
    rw [perp_prodSub, hSZ, hKZ]
  have hprodX : (S.prod K).SX = prodSub (Q.SX.map projSeed) (Q.SX.comap inrLin) := rfl
  have hinv : ∀ N : Matrix κ σ (ZMod 2), ∀ x, vLin N (vLin N x) = x := fun N x => vMap_vMap N x
  have hchar : ∀ N : Matrix κ σ (ZMod 2),
      (codeSpace Q).map (opV N).mulVecLin = codeSpace (S.prod K) ↔
        (∀ s ∈ Q.SX.map projSeed, joinVec s (N *ᵥ s) ∈ Q.SX) ∧
          (∀ s ∈ (perp Q.SZ).map projSeed, joinVec s (N *ᵥ s) ∈ perp Q.SZ) := by
    intro N
    have hval : prodSub (Q.SX.map projSeed) (Q.SX.comap inrLin) ≤
        prodSub ((perp Q.SZ).map projSeed) ((perp Q.SZ).comap inrLin) := by
      intro x hx
      rw [mem_prodSub] at hx ⊢
      exact ⟨Submodule.map_mono hQ' hx.1, Submodule.comap_mono hQ' hx.2⟩
    rw [codeSpace_eq_space, codeSpace_eq_space, opV_eq, space_map_perm _ (hinv N), hprodZ,
      hprodX, space_eq_iff (Submodule.map_mono hQ') hval, map_vLin_eq_iff, map_vLin_eq_iff]
  obtain ⟨N₀, h1, h2⟩ := exists_N0 Q.SX (perp Q.SZ) hQ'
  have hdiff : ∀ (N : Matrix κ σ (ZMod 2)) (X : Submodule (ZMod 2) (BVec (σ ⊕ κ))) (s : BVec σ),
      joinVec s (N₀ *ᵥ s) ∈ X → (joinVec s (N *ᵥ s) ∈ X ↔ (N - N₀) *ᵥ s ∈ X.comap inrLin) := by
    intro N X s hs
    rw [Submodule.mem_comap, inrLin_apply]
    have e : joinVec 0 ((N - N₀) *ᵥ s) = joinVec s (N *ᵥ s) - joinVec s (N₀ *ᵥ s) := by
      funext j
      cases j <;> simp [joinVec, sub_mulVec]
    rw [e]
    constructor
    · intro h
      exact Submodule.sub_mem _ h hs
    · intro h
      have := Submodule.add_mem _ h hs
      simpa using this
  refine ⟨hSv, hKv, ⟨N₀, (hchar N₀).2 ⟨h1, h2⟩, fun N => ?_⟩, ?_, ?_⟩
  · rw [hchar N, hSZ, hKZ, hSX, hKX]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun s hs => (hdiff N _ s (h1 s hs)).1 (a s hs),
        fun s hs => (hdiff N _ s (h2 s hs)).1 (b s hs)⟩
    · rintro ⟨a, b⟩
      exact ⟨fun s hs => (hdiff N _ s (h1 s hs)).2 (a s hs),
        fun s hs => (hdiff N _ s (h2 s hs)).2 (b s hs)⟩
  · unfold CSSCode.numLogical
    rw [hSZ, hKZ, hSX, hKX, finrank_split (perp Q.SZ), finrank_split Q.SX]
    have m1 := Submodule.finrank_mono (Submodule.map_mono (f := projSeed) hQ')
    have m2 := Submodule.finrank_mono (Submodule.comap_mono (f := inrLin) hQ')
    omega
  · rw [hchar 0, hSZ, hKZ, hSX, hKX]
    have e0 : ∀ X : Submodule (ZMod 2) (BVec (σ ⊕ κ)), X.map (vLin 0) = X := by
      intro X
      have : vLin (0 : Matrix κ σ (ZMod 2)) = LinearMap.id := by
        apply LinearMap.ext
        intro x
        funext j
        cases j <;> simp [vLin_apply, vMap, joinVec, seedPart, kernelPart]
      rw [this, Submodule.map_id]
    rw [← map_vLin_eq_iff Q.SX 0, ← map_vLin_eq_iff (perp Q.SZ) 0, e0, e0]
