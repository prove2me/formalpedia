-- Prove2me | solution 1 for CoupledLayerCodes.em_balanced_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:31:25.208326+00:00
-- url     : https://prove2.me/submissions/651d50c7-c98f-4f9a-ac9e-92ad4e21d472

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

open Classical
open CoupledLayerCodes

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  have : ∀ y : ZMod 2, -y = y := by decide
  exact this x

private lemma gpar_inv {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G) :
    gpar γ g⁻¹ = gpar γ g := by
  simp only [gpar, map_inv, toAdd_inv, zmod2_neg_eq]

private lemma emCliff_inv {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G) :
    emCliff γ g⁻¹ = emCliff γ g := by
  simp only [emCliff, map_inv, toAdd_inv, zmod2_neg_eq]

private lemma emCliff_symm {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G) :
    (emCliff γ g).symm = emCliff γ g := by
  simp only [emCliff, hadPow]
  split_ifs
  · rfl
  · ext ⟨x, z⟩ <;> rfl

private lemma rightAction_inj {G C : Type*} [Group G] (act : C → G → C)
    (hact : IsRightAction act) (g : G) : Function.Injective (fun x => act x g) := by
  intro a b hab
  have h1 := congrArg (fun x => act x g⁻¹) hab
  simp only [hact.2, mul_inv_cancel, hact.1] at h1
  exact h1

private lemma rightAction_surj {G C : Type*} [Group G] (act : C → G → C)
    (hact : IsRightAction act) (g : G) : Function.Surjective (fun x => act x g) := by
  intro y
  refine ⟨act y g⁻¹, ?_⟩
  simp only [hact.2, inv_mul_cancel, hact.1]

private lemma emSymL_to_emSymR {G C : Type*} [Group G] (K : CellCx C)
    (act : G → C → C) (γ : G →* Multiplicative (ZMod 2))
    (h : IsEmSymL K act γ) : IsEmSymR K (fun x g => act g⁻¹ x) γ := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; simp [inv_one, h.1.1]
  · intro x g k; simp [mul_inv_rev, h.1.2]
  · intro x g hg
    have hg1 : g⁻¹ = 1 := h.2.1 g⁻¹ x hg
    exact inv_eq_one.mp hg1
  · intro c g
    rw [h.2.2.1 g⁻¹ c, gpar_inv]
  · intro c g
    have hs := h.2.2.2 g⁻¹ c
    simp only [actL, actR, emCliff_symm, emCliff_inv] at hs ⊢
    exact hs

private lemma emSymR_cob_bd {G C : Type*} [Group G] (K : CellCx C)
    (act : C → G → C) (γ : G →* Multiplicative (ZMod 2))
    (hK : K.IsValid) (h : IsEmSymR K act γ) (c q : C) (g : G) :
    K.cob (act c g) (act q g) = (if gpar γ g = 0 then K.cob c q else K.bd c q) ∧
    K.bd (act c g) (act q g) = (if gpar γ g = 0 then K.bd c q else K.cob c q) := by
  have hinj := rightAction_inj act h.1 g
  have hcob_deg : ∀ a b : C, K.cob a b ≠ 0 → K.deg b = K.deg a + 1 := hK.2.2.1
  have hbd_deg : ∀ a b : C, K.bd a b ≠ 0 → K.deg a = K.deg b + 1 := by
    intro a b hab
    rw [hK.2.1] at hab
    exact hcob_deg b a hab
  have hstab_apply : ∀ a b : C, K.stab (act a g) (act b g) = emCliff γ g (K.stab a b) := by
    intro a b
    rw [h.2.2.2 a g]
    simp only [actR, permute, Finsupp.mapDomain_apply hinj, Finsupp.mapRange_apply]
  have hem0 : gpar γ g = 0 → ∀ v, emCliff γ g v = v := by
    intro hg v
    simp only [emCliff, gpar] at hg ⊢
    simp [hadPow, hg]
  have hem1 : gpar γ g ≠ 0 → ∀ v, emCliff γ g v = (v.2, v.1) := by
    intro hg v
    simp only [emCliff, gpar] at hg ⊢
    simp [hadPow, hg, hadamard]; ext <;> rfl
  have hcob_main : ∀ a b : C,
      K.cob (act a g) (act b g) = if gpar γ g = 0 then K.cob a b else K.bd a b := by
    intro a b
    rcases hK.1 a with ha | ha | ha
    · -- deg a = -1
      by_cases hg : gpar γ g = 0
      · rw [if_pos hg]
        have ha' : K.deg (act a g) = -1 := by rw [h.2.2.1 a g, if_pos hg, ha]
        have hs := congrArg Prod.fst (hstab_apply a b)
        simp only [CellCx.stab, ha, ha', ↓reduceIte, hem0 hg, Xop, ofType,
          Finsupp.mapRange_apply, PauliType.vec, Prod.smul_fst, smul_eq_mul, mul_one] at hs
        exact hs
      · rw [if_neg hg]
        have ha' : K.deg (act a g) = 1 := by rw [h.2.2.1 a g, if_neg hg, ha]; norm_num
        have h1 : K.cob (act a g) (act b g) = 0 := by
          by_contra hne
          have hb' := hcob_deg _ _ hne
          rcases hK.1 (act b g) with h | h | h <;> omega
        have h2 : K.bd a b = 0 := by
          by_contra hne
          have hb := hbd_deg _ _ hne
          rcases hK.1 b with h | h | h <;> omega
        rw [h1, h2]
    · -- deg a = 0
      have ha' : K.deg (act a g) = 0 := by
        rw [h.2.2.1 a g, ha]; split_ifs <;> norm_num
      rw [← hK.2.1 (act b g) (act a g)]
      by_cases hg : gpar γ g = 0
      · rw [if_pos hg]
        rcases hK.1 b with hb | hb | hb
        · have hb' : K.deg (act b g) = -1 := by rw [h.2.2.1 b g, if_pos hg, hb]
          have h1 : K.bd (act b g) (act a g) = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          have h2 : K.cob a b = 0 := by
            by_contra hne
            have := hcob_deg _ _ hne
            omega
          rw [h1, h2]
        · have hb' : K.deg (act b g) = 0 := by rw [h.2.2.1 b g, if_pos hg, hb]
          have h1 : K.bd (act b g) (act a g) = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          have h2 : K.cob a b = 0 := by
            by_contra hne
            have := hcob_deg _ _ hne
            omega
          rw [h1, h2]
        · have hb' : K.deg (act b g) = 1 := by rw [h.2.2.1 b g, if_pos hg, hb]
          have hs := congrArg Prod.snd (hstab_apply b a)
          simp only [CellCx.stab, hb, hb', show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, hem0 hg,
            Zop, ofType, Finsupp.mapRange_apply, PauliType.vec, Prod.smul_snd, smul_eq_mul, mul_one] at hs
          rw [hs, hK.2.1 b a]
      · rw [if_neg hg]
        rcases hK.1 b with hb | hb | hb
        · have hb' : K.deg (act b g) = 1 := by rw [h.2.2.1 b g, if_neg hg, hb]; norm_num
          have hs := congrArg Prod.snd (hstab_apply b a)
          simp only [CellCx.stab, hb, hb', show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, hem1 hg,
            Zop, Xop, ofType, Finsupp.mapRange_apply, PauliType.vec, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, mul_one, mul_zero] at hs
          rw [hs, hK.2.1 a b]
        · have hb' : K.deg (act b g) = 0 := by rw [h.2.2.1 b g, if_neg hg, hb]; norm_num
          have h1 : K.bd (act b g) (act a g) = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          have h2 : K.bd a b = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          rw [h1, h2]
        · have hb' : K.deg (act b g) = -1 := by rw [h.2.2.1 b g, if_neg hg, hb]
          have h1 : K.bd (act b g) (act a g) = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          have h2 : K.bd a b = 0 := by
            by_contra hne
            have := hbd_deg _ _ hne
            omega
          rw [h1, h2]
    · -- deg a = 1
      by_cases hg : gpar γ g = 0
      · rw [if_pos hg]
        have ha' : K.deg (act a g) = 1 := by rw [h.2.2.1 a g, if_pos hg, ha]
        have h1 : K.cob (act a g) (act b g) = 0 := by
          by_contra hne
          have := hcob_deg _ _ hne
          rcases hK.1 (act b g) with h | h | h <;> omega
        have h2 : K.cob a b = 0 := by
          by_contra hne
          have := hcob_deg _ _ hne
          rcases hK.1 b with h | h | h <;> omega
        rw [h1, h2]
      · rw [if_neg hg]
        have ha' : K.deg (act a g) = -1 := by rw [h.2.2.1 a g, if_neg hg, ha]
        have hs := congrArg Prod.fst (hstab_apply a b)
        simp only [CellCx.stab, ha, ha', show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, hem1 hg,
          Xop, Zop, ofType, Finsupp.mapRange_apply, PauliType.vec, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, mul_one, mul_zero] at hs
        exact hs
  refine ⟨hcob_main c q, ?_⟩
  rw [hK.2.1 (act c g) (act q g), hcob_main q c, hK.2.1 c q, hK.2.1 q c]

private lemma mapDomain_prod_fst {C1 C2 : Type*} (f : C1 →₀ ZMod 2) (y1 : C2) (x2 : C1) (y2 : C2) :
    Finsupp.mapDomain (fun x => (x, y1)) f (x2, y2) = if y1 = y2 then f x2 else 0 := by
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b hab => congrArg Prod.fst hab) f x2
  · exact Finsupp.mapDomain_notin_range f (x2, y2) (by rintro ⟨x, hx⟩; exact h (congrArg Prod.snd hx))

private lemma mapDomain_prod_snd {C1 C2 : Type*} (g : C2 →₀ ZMod 2) (x1 : C1) (x2 : C1) (y2 : C2) :
    Finsupp.mapDomain (fun y => (x1, y)) g (x2, y2) = if x1 = x2 then g y2 else 0 := by
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b hab => congrArg Prod.snd hab) g y2
  · exact Finsupp.mapDomain_notin_range g (x2, y2) (by rintro ⟨y, hy⟩; exact h (congrArg Prod.fst hy))

theorem solution {G C1 C2 : Type*} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ) :
    IsRightAction (prodAct act1 act2) ∧ IsFreeRight (prodAct act1 act2) ∧
    (∀ j g, (K1.tensor K2).deg (prodAct act1 act2 j g) =
      if gpar γ g = 0 then (K1.tensor K2).deg j else -(K1.tensor K2).deg j) ∧
    (∀ j g, (K1.tensor K2).stab (prodAct act1 act2 j g) =
      actR (prodAct act1 act2) (emCliff γ) g ((K1.tensor K2).stab j)) ∧
    ∀ j p p', p ∈ ((K1.tensor K2).stab j).support → p' ∈ ((K1.tensor K2).stab j).support →
      (∃ g, p' = prodAct act1 act2 p g) → p = p' := by
  have h2R := emSymL_to_emSymR K2 act2 γ h2
  have hRact : IsRightAction (prodAct act1 act2) := by
    refine ⟨?_, ?_⟩
    · intro x
      rcases x with ⟨x1, x2⟩
      have h21 : act2 (1 : G)⁻¹ x2 = x2 := h2R.1.1 x2
      simp only [prodAct]
      rw [h1.1.1, h21]
    · intro x g k
      rcases x with ⟨x1, x2⟩
      have h22 : act2 k⁻¹ (act2 g⁻¹ x2) = act2 (g * k)⁻¹ x2 := h2R.1.2 x2 g k
      simp only [prodAct]
      rw [h1.1.2, h22]
  have hFree : IsFreeRight (prodAct act1 act2) := by
    intro x g hx
    simp only [prodAct, Prod.ext_iff] at hx
    exact h1.2.1 x.1 g hx.1
  have hDeg : ∀ j g, (K1.tensor K2).deg (prodAct act1 act2 j g) =
      if gpar γ g = 0 then (K1.tensor K2).deg j else -(K1.tensor K2).deg j := by
    intro j g
    simp only [CellCx.tensor, prodAct, h1.2.2.1 j.1 g, h2R.2.2.1 j.2 g]
    split_ifs <;> ring
  refine ⟨hRact, hFree, hDeg, ?_, ?_⟩
  · intro j g
    refine Finsupp.ext fun q => ?_
    have hinj := rightAction_inj (prodAct act1 act2) hRact g
    have hsurj := rightAction_surj (prodAct act1 act2) hRact g
    rcases hsurj q with ⟨⟨q01, q02⟩, rfl⟩
    simp only [actR, permute, Finsupp.mapDomain_apply hinj, Finsupp.mapRange_apply]
    have h1_inj := rightAction_inj act1 h1.1 g
    have h2_inj := rightAction_inj (fun x g => act2 g⁻¹ x) h2R.1 g
    have hcob : (K1.tensor K2).cob (prodAct act1 act2 j g) (prodAct act1 act2 (q01, q02) g) =
        if gpar γ g = 0 then (K1.tensor K2).cob j (q01, q02) else (K1.tensor K2).bd j (q01, q02) := by
      simp only [CellCx.tensor, prodAct, Finsupp.add_apply, mapDomain_prod_fst, mapDomain_prod_snd]
      rw [h2_inj.eq_iff, h1_inj.eq_iff,
        (emSymR_cob_bd K1 act1 γ hK1 h1 j.1 q01 g).1,
        (emSymR_cob_bd K2 _ γ hK2 h2R j.2 q02 g).1]
      split_ifs <;> rfl
    have hbd : (K1.tensor K2).bd (prodAct act1 act2 j g) (prodAct act1 act2 (q01, q02) g) =
        if gpar γ g = 0 then (K1.tensor K2).bd j (q01, q02) else (K1.tensor K2).cob j (q01, q02) := by
      simp only [CellCx.tensor, prodAct, Finsupp.add_apply, mapDomain_prod_fst, mapDomain_prod_snd]
      rw [h2_inj.eq_iff, h1_inj.eq_iff,
        (emSymR_cob_bd K1 act1 γ hK1 h1 j.1 q01 g).2,
        (emSymR_cob_bd K2 _ γ hK2 h2R j.2 q02 g).2]
      split_ifs <;> rfl
    have hdegj := hDeg j g
    by_cases hg : gpar γ g = 0
    · have hem : emCliff γ g = LinearEquiv.refl (ZMod 2) Pauli1 := by
        simp only [emCliff, gpar] at hg ⊢
        simp [hadPow, hg]
      rw [if_pos hg] at hdegj hcob hbd
      simp only [CellCx.stab, hdegj, hem, LinearEquiv.refl_apply]
      split_ifs
      · simp [Xop, ofType, hcob]
      · simp [Zop, ofType, hbd]
      · rfl
    · have hem : emCliff γ g = hadamard := by
        simp only [emCliff, gpar] at hg ⊢
        simp [hadPow, hg]
      rw [if_neg hg] at hdegj hcob hbd
      simp only [CellCx.stab, hdegj, hem]
      by_cases hm1 : (K1.tensor K2).deg j = -1
      · have hm1' : -(K1.tensor K2).deg j = 1 := by omega
        rw [hm1']
        simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
        simp only [Zop, Xop, ofType, Finsupp.mapRange_apply, hbd, hm1, ↓reduceIte, map_smul]
        rfl
      · by_cases hp1 : (K1.tensor K2).deg j = 1
        · have hp1' : -(K1.tensor K2).deg j = -1 := by omega
          rw [hp1']
          simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
          simp only [Zop, Xop, ofType, Finsupp.mapRange_apply, hcob, hp1, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, map_smul]
          rfl
        · have hn1 : -(K1.tensor K2).deg j ≠ -1 := by omega
          have hn2 : -(K1.tensor K2).deg j ≠ 1 := by omega
          simp only [hm1, hp1, hn1, hn2, ↓reduceIte, Finsupp.zero_apply, map_zero]
  · intro j p p' hp hp' ⟨g, hg⟩
    have hsupp_mem : ∀ x, x ∈ ((K1.tensor K2).stab j).support →
        ((x.2 = j.2 ∧ ((K1.tensor K2).deg j = -1 → K1.cob j.1 x.1 ≠ 0) ∧
            ((K1.tensor K2).deg j = 1 → K1.bd j.1 x.1 ≠ 0)) ∨
         (x.1 = j.1 ∧ ((K1.tensor K2).deg j = -1 → K2.cob j.2 x.2 ≠ 0) ∧
            ((K1.tensor K2).deg j = 1 → K2.bd j.2 x.2 ≠ 0))) ∧
        ((K1.tensor K2).deg j = -1 ∨ (K1.tensor K2).deg j = 1) := by
      rintro ⟨x1, x2⟩ hx
      rw [Finsupp.mem_support_iff] at hx
      simp only [CellCx.stab] at hx
      split_ifs at hx with hd1 hd2
      · refine ⟨?_, Or.inl hd1⟩
        simp only [Xop, ofType, Finsupp.mapRange_apply, CellCx.tensor, Finsupp.add_apply,
          mapDomain_prod_fst, mapDomain_prod_snd] at hx
        by_cases h2x : j.2 = x2
        · left
          refine ⟨h2x.symm, fun _ => ?_, fun h12 => by omega⟩
          intro h0
          apply hx
          have h20 : K2.cob j.2 x2 = 0 := by
            by_contra hne
            have hdn := hK2.2.2.1 j.2 x2 hne
            rw [← h2x] at hdn
            omega
          dsimp only at h0
          rw [h0, h20]
          simp [h2x]
        · by_cases h1x : j.1 = x1
          · right
            refine ⟨h1x.symm, fun _ => ?_, fun h12 => by omega⟩
            intro h0
            apply hx
            dsimp only at h0
            simp [h2x, h1x, h0]
          · exfalso; apply hx; simp [h2x, h1x]
      · refine ⟨?_, Or.inr hd2⟩
        simp only [Zop, ofType, Finsupp.mapRange_apply, CellCx.tensor, Finsupp.add_apply,
          mapDomain_prod_fst, mapDomain_prod_snd] at hx
        by_cases h2x : j.2 = x2
        · left
          refine ⟨h2x.symm, fun hm1 => by omega, fun _ => ?_⟩
          intro h0
          apply hx
          have h20 : K2.bd j.2 x2 = 0 := by
            by_contra hne
            rw [hK2.2.1] at hne
            have hdn := hK2.2.2.1 x2 j.2 hne
            rw [← h2x] at hdn
            omega
          dsimp only at h0
          rw [h0, h20]
          simp [h2x]
        · by_cases h1x : j.1 = x1
          · right
            refine ⟨h1x.symm, fun hm1 => by omega, fun _ => ?_⟩
            intro h0
            apply hx
            dsimp only at h0
            simp [h2x, h1x, h0]
          · exfalso; apply hx; simp [h2x, h1x]
      · simp at hx
    rcases hsupp_mem p hp with ⟨hp_side, hdegj⟩
    rcases hsupp_mem p' hp' with ⟨hp'_side, _⟩
    have hg1 : p'.1 = act1 p.1 g := congrArg Prod.fst hg
    have hg2 : p'.2 = act2 g⁻¹ p.2 := congrArg Prod.snd hg
    have hdone : g = 1 → p = p' := by
      intro hgone
      subst hgone
      have h21 : act2 (1 : G)⁻¹ p.2 = p.2 := h2R.1.1 p.2
      simp only [prodAct] at hg
      rw [h1.1.1, h21] at hg
      exact hg.symm
    rcases hp_side with ⟨hp2, hpc1, hpb1⟩ | ⟨hp1, hpc2, hpb2⟩ <;>
    rcases hp'_side with ⟨hp'2, hp'c1, hp'b1⟩ | ⟨hp'1, hp'c2, hp'b2⟩
    · apply hdone
      apply h2R.2.1 j.2 g
      calc act2 g⁻¹ j.2 = act2 g⁻¹ p.2 := by rw [hp2]
        _ = p'.2 := hg2.symm
        _ = j.2 := hp'2
    · exfalso
      have hdeg1' : K1.deg p'.1 = if gpar γ g = 0 then K1.deg p.1 else -K1.deg p.1 := by
        rw [hg1, h1.2.2.1]
      rcases hdegj with hjm1 | hjp1
      · have hp_deg : K1.deg p.1 = K1.deg j.1 + 1 := hK1.2.2.1 _ _ (hpc1 hjm1)
        have hp'2_deg : K2.deg p'.2 = K2.deg j.2 + 1 := hK2.2.2.1 _ _ (hp'c2 hjm1)
        have hdeg2' : K2.deg p'.2 = if gpar γ g = 0 then K2.deg p.2 else -K2.deg p.2 := by
          rw [hg2, h2R.2.2.1]
        have hsum : K1.deg j.1 + K2.deg j.2 = -1 := hjm1
        rcases hK1.1 j.1 with h1d | h1d | h1d <;> rcases hK2.1 j.2 with h2d | h2d | h2d <;>
          simp only [hp'1, hp2] at hdeg1' hdeg2' <;> split_ifs at hdeg1' hdeg2' <;> omega
      · have hbd1 : K1.cob p.1 j.1 ≠ 0 := by rw [← hK1.2.1]; exact hpb1 hjp1
        have hp_deg : K1.deg j.1 = K1.deg p.1 + 1 := hK1.2.2.1 _ _ hbd1
        have hbd2 : K2.cob p'.2 j.2 ≠ 0 := by rw [← hK2.2.1]; exact hp'b2 hjp1
        have hp'2_deg : K2.deg j.2 = K2.deg p'.2 + 1 := hK2.2.2.1 _ _ hbd2
        have hdeg2' : K2.deg p'.2 = if gpar γ g = 0 then K2.deg p.2 else -K2.deg p.2 := by
          rw [hg2, h2R.2.2.1]
        have hsum : K1.deg j.1 + K2.deg j.2 = 1 := hjp1
        rcases hK1.1 j.1 with h1d | h1d | h1d <;> rcases hK2.1 j.2 with h2d | h2d | h2d <;>
          simp only [hp'1, hp2] at hdeg1' hdeg2' <;> split_ifs at hdeg1' hdeg2' <;> omega
    · exfalso
      have hdeg1' : K1.deg p'.1 = if gpar γ g = 0 then K1.deg p.1 else -K1.deg p.1 := by
        rw [hg1, h1.2.2.1]
      have hdeg2' : K2.deg p'.2 = if gpar γ g = 0 then K2.deg p.2 else -K2.deg p.2 := by
        rw [hg2, h2R.2.2.1]
      rcases hdegj with hjm1 | hjp1
      · have hp2_deg : K2.deg p.2 = K2.deg j.2 + 1 := hK2.2.2.1 _ _ (hpc2 hjm1)
        have hp'1_deg : K1.deg p'.1 = K1.deg j.1 + 1 := hK1.2.2.1 _ _ (hp'c1 hjm1)
        have hsum : K1.deg j.1 + K2.deg j.2 = -1 := hjm1
        rcases hK1.1 j.1 with h1d | h1d | h1d <;> rcases hK2.1 j.2 with h2d | h2d | h2d <;>
          simp only [hp1, hp'2] at hdeg1' hdeg2' <;> split_ifs at hdeg1' hdeg2' <;> omega
      · have hbd2 : K2.cob p.2 j.2 ≠ 0 := by rw [← hK2.2.1]; exact hpb2 hjp1
        have hp2_deg : K2.deg j.2 = K2.deg p.2 + 1 := hK2.2.2.1 _ _ hbd2
        have hbd1 : K1.cob p'.1 j.1 ≠ 0 := by rw [← hK1.2.1]; exact hp'b1 hjp1
        have hp'1_deg : K1.deg j.1 = K1.deg p'.1 + 1 := hK1.2.2.1 _ _ hbd1
        have hsum : K1.deg j.1 + K2.deg j.2 = 1 := hjp1
        rcases hK1.1 j.1 with h1d | h1d | h1d <;> rcases hK2.1 j.2 with h2d | h2d | h2d <;>
          simp only [hp1, hp'2] at hdeg1' hdeg2' <;> split_ifs at hdeg1' hdeg2' <;> omega
    · apply hdone
      apply h1.2.1 j.1 g
      calc act1 j.1 g = act1 p.1 g := by rw [hp1]
        _ = p'.1 := hg1.symm
        _ = j.1 := hp'1
