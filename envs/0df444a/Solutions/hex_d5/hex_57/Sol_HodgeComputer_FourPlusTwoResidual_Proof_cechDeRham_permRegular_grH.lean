-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_grH
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:05:02.185415+00:00
-- url     : https://prove2.me/submissions/37f4d293-80ee-4607-8c8e-5e6e88dfa0b9

import Definitions.hex_ec.hex_22.Def_HodgeComputerFormal_CechDeRham_PermRegular_GrModel

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section PermRegularGrHProof

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

lemma grEig_comm_grD {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
    (f : GrForm A t ι M p) :
    grEig (K := K) t (M + 1) (p + 1) (grD (K := K) t b M p f) =
      grD (K := K) t b M p (grEig (K := K) t M p f) := by
  have hwedge_eig : ∀ (i : Fin c) (u : Set.powersetCard (Fin c ⊕ ι) p →₀ (A ⧸ seqIdeal t)),
      finsuppScale (K := K) (fun s' => ((M + 1 + missingCount s' : ℕ) : K))
          (mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p) u) =
      mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p)
          (finsuppScale (K := K) (fun s => ((M + missingCount s : ℕ) : K)) u) := by
    intro i u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | single s r =>
      ext s'
      rw [finsuppScale_single, mapGr_single, mapGr_single,
          finsuppScale_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply]
      by_cases his : Sum.inl i ∈ s
      · rw [extWedge_basis_of_mem b p (Sum.inl i) s his, map_zero, Finsupp.zero_apply,
            zero_smul, zero_smul, smul_zero]
      · let sIns : Set.powersetCard (Fin c ⊕ ι) (p + 1) :=
          ⟨insert (Sum.inl i) s.1, by
            change (insert (Sum.inl i) s.1).card = p + 1
            rw [Finset.card_insert_of_notMem his, s.2]⟩
        by_cases hs' : s' = sIns
        · subst hs'
          have hmem_sIns : ∀ x : Fin c ⊕ ι, x ∈ sIns ↔ x = Sum.inl i ∨ x ∈ s := fun x => by
            rw [← Set.powersetCard.mem_coe_iff (s := sIns), ← Set.powersetCard.mem_coe_iff (s := s)]
            exact Finset.mem_insert
          have hmiss : missingCount sIns + 1 = missingCount s := by
            classical
            change (Finset.univ.filter fun j : Fin c => Sum.inl j ∉ sIns).card + 1 =
              (Finset.univ.filter fun j : Fin c => Sum.inl j ∉ s).card
            have hset : (Finset.univ.filter fun j : Fin c => Sum.inl j ∉ s) =
                insert i (Finset.univ.filter fun j : Fin c => Sum.inl j ∉ sIns) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                hmem_sIns, not_or]
              by_cases hji : j = i
              · subst hji; simp [his]
              · simp [hji]
            have hi_not : i ∉ Finset.univ.filter fun j : Fin c => Sum.inl j ∉ sIns := by
              simp [hmem_sIns]
            rw [hset, Finset.card_insert_of_notMem hi_not]
          have hnum : M + 1 + missingCount sIns = M + missingCount s := by omega
          rw [hnum, ← algebraMap_smul A (((M + missingCount s : ℕ) : K)), smul_comm, algebraMap_smul]
        · have hzero : (b.exteriorPower (p + 1)).repr
              (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)) s' = 0 := by
            rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
                exteriorPower.ιMulti_family, extWedge_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
            obtain ⟨x, hxs', hxnot⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s' sIns).mp hs'
            obtain ⟨col, hcol⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s' x).mpr hxs'
            apply Matrix.det_eq_zero_of_column_eq_zero col
            intro row
            simp only [Matrix.of_apply, hcol]
            cases row using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero, Module.Basis.coord_apply, Module.Basis.repr_self]
              exact Finsupp.single_eq_of_ne (fun h => hxnot (by
                rw [← Set.powersetCard.mem_coe_iff]
                change x ∈ insert (Sum.inl i) s.1; rw [← h]; exact Finset.mem_insert_self _ _))
            | succ r =>
              simp only [Fin.cons_succ, Function.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
              exact Finsupp.single_eq_of_ne (fun h => hxnot (by
                rw [← Set.powersetCard.mem_coe_iff]
                change x ∈ insert (Sum.inl i) s.1
                rw [h]
                exact Finset.mem_insert_of_mem (by
                  rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
                  exact ⟨r, rfl⟩)))
          rw [hzero, zero_smul, zero_smul, smul_zero]
  funext β
  change finsuppScale (K := K) (fun s' => ((M + 1 + missingCount s' : ℕ) : K)) (∑ i : Fin c, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < β.1 i
  · rw [dif_pos h, dif_pos h, map_smul, hwedge_eig]
    rfl
  · rw [dif_neg h, dif_neg h, map_zero]

/-- **Cartan Homotopy Identity on `GrForm`:**
- When `p = 0`: `grH M 0 (grD M 0 f) = grEig M 0 f`.
- When `M = 0`: `grH 0 p (grD 0 p f) = grEig 0 p f`.
- When `M = M' + 1`, `p = p' + 1`: `grH (M'+1) (p'+1) (grD (M'+1) (p'+1) f) + grD M' p' (grH M' p' f) = grEig (M'+1) (p'+1) f`! -/
lemma grH_grD_zero_p {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M : ℕ)
    (f : GrForm A t ι M 0) :
    grH (K := K) t b M 0 (grD (K := K) t b M 0 f) = grEig (K := K) t M 0 f := by
  funext α
  change ∑ j : Fin c, mapGr b (extContract (b.coord (Sum.inl j)) 0)
      (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
        (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) 0) (f (decIdx i (incIdx j α) h))
      else 0) = _
  have hterm : ∀ j : Fin c,
      mapGr b (Q := A ⧸ seqIdeal t) (extContract (b.coord (Sum.inl j)) 0)
        (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
          (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) 0) (f (decIdx i (incIdx j α) h))
        else 0) =
      ((α.1 j + 1 : ℕ) : K) • f α := by
    intro j
    rw [map_sum, Finset.sum_eq_single j]
    · have hpos : 0 < (incIdx j α).1 j := by simp [incIdx]
      rw [dif_pos hpos, ← algebraMap_smul A (((incIdx j α).1 j : ℕ) : K), map_smul,
          algebraMap_smul, ← LinearMap.comp_apply, ← mapGr_comp, extContract_extWedge_zero]
      have hcoord : b.coord (Sum.inl j) (b (Sum.inl j)) = 1 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      rw [hcoord, one_smul, mapGr_id, LinearMap.id_apply, decIdx_incIdx_self]
      simp [incIdx]
    · intro i _ hij
      by_cases hpos : 0 < (incIdx j α).1 i
      · rw [dif_pos hpos, ← algebraMap_smul A (((incIdx j α).1 i : ℕ) : K), map_smul,
            algebraMap_smul, ← LinearMap.comp_apply, ← mapGr_comp, extContract_extWedge_zero]
        have hcoord : b.coord (Sum.inl j) (b (Sum.inl i)) = 0 := by
          simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]
        rw [hcoord, zero_smul, mapGr_zero, LinearMap.zero_apply, smul_zero]
      · rw [dif_neg hpos, map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hterm, ← Finset.sum_smul]
  ext s
  have hmiss : missingCount s = c := by
    classical
    change (Finset.univ.filter fun i : Fin c => Sum.inl i ∉ s).card = c
    have hfilt : (Finset.univ.filter fun i : Fin c => Sum.inl i ∉ s) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hmem
      have hcard : s.1.card = 0 := s.2
      rw [Finset.card_eq_zero] at hcard
      rw [← Set.powersetCard.mem_coe_iff] at hmem
      exact Finset.notMem_empty _ (hcard ▸ hmem)
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ j : Fin c, ((α.1 j + 1 : ℕ) : K)) = ((M + missingCount s : ℕ) : K) := by
    rw [hmiss, ← Nat.cast_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    exact congrArg (· + c) α.2
  simp only [grEig, LinearMap.coe_mk, AddHom.coe_mk, finsuppScale_apply, Finsupp.smul_apply, hsum]

lemma grH_grD_zero_M {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (p : ℕ)
    (f : GrForm A t ι 0 p) :
    grH (K := K) t b 0 p (grD (K := K) t b 0 p f) = grEig (K := K) t 0 p f := by
  funext α
  have hα0 : ∀ i : Fin c, α.1 i = 0 := fun i => by
    have hle : α.1 i ≤ multiDeg α.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h0 := α.2
    omega
  change ∑ j : Fin c, mapGr b (extContract (b.coord (Sum.inl j)) p)
      (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
        (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) p) (f (decIdx i (incIdx j α) h))
      else 0) = _
  have hterm : ∀ j : Fin c,
      mapGr b (Q := A ⧸ seqIdeal t) (extContract (b.coord (Sum.inl j)) p)
        (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
          (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) p) (f (decIdx i (incIdx j α) h))
        else 0) =
      mapGr b (Q := A ⧸ seqIdeal t) ((extContract (b.coord (Sum.inl j)) p).comp (extWedge (b (Sum.inl j)) p)) (f α) := by
    intro j
    rw [map_sum, Finset.sum_eq_single j]
    · have hpos : 0 < (incIdx j α).1 j := by simp [incIdx]
      rw [dif_pos hpos]
      have hval : (incIdx j α).1 j = 1 := by simp [incIdx, hα0 j]
      rw [hval, Nat.cast_one, one_smul, ← LinearMap.comp_apply, ← mapGr_comp, decIdx_incIdx_self]
    · intro i _ hij
      have hnot : ¬ 0 < (incIdx j α).1 i := by
        simp [incIdx, Function.update_of_ne hij, hα0 i]
      rw [dif_neg hnot, map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hterm]
  have hdiag : ∀ u : Set.powersetCard (Fin c ⊕ ι) p →₀ (A ⧸ seqIdeal t),
      (∑ j : Fin c, mapGr b (Q := A ⧸ seqIdeal t)
        ((extContract (b.coord (Sum.inl j)) p).comp (extWedge (b (Sum.inl j)) p)) u) =
      finsuppScale (K := K) (fun s => ((0 + missingCount s : ℕ) : K)) u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, Finset.sum_add_distrib, hu₁, hu₂]
    | single s r =>
      ext s'
      rw [finsupp_finset_sum_apply, finsuppScale_single]
      classical
      have hstep : ∀ j : Fin c,
          mapGr b (Q := A ⧸ seqIdeal t)
            ((extContract (b.coord (Sum.inl j)) p).comp (extWedge (b (Sum.inl j)) p))
            (Finsupp.single s r) s' =
          if Sum.inl j ∉ s then Finsupp.single s r s' else 0 := by
        intro j
        rw [mapGr_single, Finsupp.mapRange_apply, LinearMap.comp_apply]
        by_cases hj : Sum.inl j ∈ s
        · rw [if_neg (not_not.mpr hj), extWedge_basis_of_mem b p (Sum.inl j) s hj,
              map_zero, map_zero, Finsupp.zero_apply, zero_smul]
        · rw [if_pos hj, extContract_extWedge_basis_of_notMem b p (Sum.inl j) s hj,
              Module.Basis.repr_self]
          by_cases hss' : s = s'
          · subst hss'; simp
          · simp [hss']
      simp_rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul K]
      by_cases hss' : s = s'
      · subst hss'
        simp only [Finsupp.single_eq_same, zero_add]
        rfl
      · simp [hss']
  exact hdiag (f α)

lemma grH_grD_add_grD_grH {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
    (f : GrForm A t ι (M + 1) (p + 1)) :
    grH (K := K) t b (M + 1) (p + 1) (grD (K := K) t b (M + 1) (p + 1) f) +
      grD (K := K) t b M p (grH (K := K) t b M p f) =
    grEig (K := K) t (M + 1) (p + 1) f := by
  funext α
  change (∑ j : Fin c, mapGr b (Q := A ⧸ seqIdeal t) (extContract (b.coord (Sum.inl j)) (p + 1))
      (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
        (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) (p + 1)) (f (decIdx i (incIdx j α) h))
      else 0)) +
    (∑ i : Fin c, if h : 0 < α.1 i then
      ((α.1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) p)
        (∑ j : Fin c, mapGr b (extContract (b.coord (Sum.inl j)) p) (f (incIdx j (decIdx i α h))))
    else 0) = _
  have h1 :
      (∑ j : Fin c, mapGr b (Q := A ⧸ seqIdeal t) (extContract (b.coord (Sum.inl j)) (p + 1))
        (∑ i : Fin c, if h : 0 < (incIdx j α).1 i then
          (((incIdx j α).1 i : ℕ) : K) • mapGr b (extWedge (b (Sum.inl i)) (p + 1)) (f (decIdx i (incIdx j α) h))
        else 0)) =
      ∑ i : Fin c, ∑ j : Fin c,
        if h : 0 < (incIdx j α).1 i then
          (((incIdx j α).1 i : ℕ) : K) •
            mapGr b (Q := A ⧸ seqIdeal t)
              ((extContract (b.coord (Sum.inl j)) (p + 1)).comp (extWedge (b (Sum.inl i)) (p + 1)))
              (f (decIdx i (incIdx j α) h))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < (incIdx j α).1 i
    · rw [dif_pos h, dif_pos h, ← algebraMap_smul A (((incIdx j α).1 i : ℕ) : K),
          map_smul, algebraMap_smul, ← LinearMap.comp_apply, ← mapGr_comp]
    · rw [dif_neg h, dif_neg h, map_zero]
  have h2 :
      (∑ i : Fin c, if h : 0 < α.1 i then
        ((α.1 i : ℕ) : K) • mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p)
          (∑ j : Fin c, mapGr b (extContract (b.coord (Sum.inl j)) p) (f (incIdx j (decIdx i α h))))
      else 0) =
      ∑ i : Fin c, ∑ j : Fin c,
        if h : 0 < α.1 i then
          ((α.1 i : ℕ) : K) •
            mapGr b (Q := A ⧸ seqIdeal t)
              ((extWedge (b (Sum.inl i)) p).comp (extContract (b.coord (Sum.inl j)) p))
              (f (incIdx j (decIdx i α h)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < α.1 i
    · rw [dif_pos h, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos h, ← LinearMap.comp_apply, ← mapGr_comp]
    · rw [dif_neg h]
      exact (Finset.sum_eq_zero fun j _ => dif_neg h).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hinner : ∀ i : Fin c,
      (∑ j : Fin c,
        if h : 0 < (incIdx j α).1 i then
          (((incIdx j α).1 i : ℕ) : K) •
            mapGr b (Q := A ⧸ seqIdeal t)
              ((extContract (b.coord (Sum.inl j)) (p + 1)).comp (extWedge (b (Sum.inl i)) (p + 1)))
              (f (decIdx i (incIdx j α) h))
        else 0) +
      (∑ j : Fin c,
        if h : 0 < α.1 i then
          ((α.1 i : ℕ) : K) •
            mapGr b (Q := A ⧸ seqIdeal t)
              ((extWedge (b (Sum.inl i)) p).comp (extContract (b.coord (Sum.inl j)) p))
              (f (incIdx j (decIdx i α h)))
        else 0) =
      ((α.1 i : ℕ) : K) • f α +
        mapGr b (Q := A ⧸ seqIdeal t)
          ((extContract (b.coord (Sum.inl i)) (p + 1)).comp (extWedge (b (Sum.inl i)) (p + 1)))
          (f α) := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · have hpos1 : 0 < (incIdx i α).1 i := by simp [incIdx]
      rw [dif_pos hpos1, decIdx_incIdx_self]
      have hval : (incIdx i α).1 i = α.1 i + 1 := by simp [incIdx]
      rw [hval, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      by_cases hpos2 : 0 < α.1 i
      · rw [dif_pos hpos2, incIdx_decIdx_self, add_right_comm, ← smul_add,
            ← LinearMap.add_apply, ← mapGr_add, extContract_extWedge_add]
        have hcoord : b.coord (Sum.inl i) (b (Sum.inl i)) = 1 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
        rw [hcoord, one_smul, mapGr_id, LinearMap.id_apply]
      · have h0 : α.1 i = 0 := by omega
        rw [dif_neg hpos2, add_zero, h0, Nat.cast_zero, zero_smul, zero_smul, zero_add]
    · intro j _ hji
      have hval : (incIdx j α).1 i = α.1 i := by simp [incIdx, Function.update_of_ne (Ne.symm hji)]
      by_cases hpos2 : 0 < α.1 i
      · have hpos1 : 0 < (incIdx j α).1 i := hval.symm ▸ hpos2
        rw [dif_pos hpos1, dif_pos hpos2, hval,
            decIdx_incIdx_comm (Ne.symm hji) α hpos1 hpos2, ← smul_add,
            ← LinearMap.add_apply, ← mapGr_add, extContract_extWedge_add]
        have hcoord : b.coord (Sum.inl j) (b (Sum.inl i)) = 0 := by
          simp [Module.Basis.coord_apply, Module.Basis.repr_self, Ne.symm hji]
        rw [hcoord, zero_smul, mapGr_zero, LinearMap.zero_apply, smul_zero]
      · have hpos1 : ¬ 0 < (incIdx j α).1 i := hval.symm ▸ hpos2
        rw [dif_neg hpos1, dif_neg hpos2, add_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsumα : (∑ i : Fin c, ((α.1 i : ℕ) : K)) = ((M + 1 : ℕ) : K) := by
    rw [← Nat.cast_sum]; exact congrArg Nat.cast α.2
  rw [hsumα]
  have hdiag : ∀ u : Set.powersetCard (Fin c ⊕ ι) (p + 1) →₀ (A ⧸ seqIdeal t),
      ((M + 1 : ℕ) : K) • u +
        (∑ i : Fin c, mapGr b (Q := A ⧸ seqIdeal t)
          ((extContract (b.coord (Sum.inl i)) (p + 1)).comp (extWedge (b (Sum.inl i)) (p + 1))) u) =
      finsuppScale (K := K) (fun s => ((M + 1 + missingCount s : ℕ) : K)) u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [smul_add, map_add, Finset.sum_add_distrib]
      rw [← hu₁, ← hu₂]; abel
    | single s r =>
      ext s'
      rw [Finsupp.add_apply, Finsupp.smul_apply, finsupp_finset_sum_apply, finsuppScale_single]
      classical
      have hstep : ∀ i : Fin c,
          mapGr b (Q := A ⧸ seqIdeal t)
            ((extContract (b.coord (Sum.inl i)) (p + 1)).comp (extWedge (b (Sum.inl i)) (p + 1)))
            (Finsupp.single s r) s' =
          if Sum.inl i ∉ s then Finsupp.single s r s' else 0 := by
        intro i
        rw [mapGr_single, Finsupp.mapRange_apply, LinearMap.comp_apply]
        by_cases hi : Sum.inl i ∈ s
        · rw [if_neg (not_not.mpr hi), extWedge_basis_of_mem b (p + 1) (Sum.inl i) s hi,
              map_zero, map_zero, Finsupp.zero_apply, zero_smul]
        · rw [if_pos hi, extContract_extWedge_basis_of_notMem b (p + 1) (Sum.inl i) s hi,
              Module.Basis.repr_self]
          by_cases hss' : s = s'
          · subst hss'; simp
          · simp [hss']
      simp_rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul K, ← add_smul, ← Nat.cast_add]
      by_cases hss' : s = s'
      · subst hss'
        simp only [Finsupp.single_eq_same]
        rfl
      · simp [hss']
  exact hdiag (f α)

/-! ### Projection `filtProj : filtK N p →ₗ[K] GrForm (N+p) p` & Filtration Descent -/

end PermRegularGrHProof

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.PermRegularGrHBundle.{u, v} where
  grEig_comm_grD := fun {_} _ {_} _ _ {_} t {_} _ b M p f =>
    HodgeComputer.CechDeRham.grEig_comm_grD t b M p f
  grH_grD_zero_p := fun {_} _ {_} _ _ {_} t {_} _ b M f =>
    HodgeComputer.CechDeRham.grH_grD_zero_p t b M f
  grH_grD_zero_M := fun {_} _ {_} _ _ {_} t {_} _ b p f =>
    HodgeComputer.CechDeRham.grH_grD_zero_M t b p f
  grH_grD_add_grD_grH := fun {_} _ {_} _ _ {_} t {_} _ b M p f =>
    HodgeComputer.CechDeRham.grH_grD_add_grD_grH t b M p f
