-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.complex_doubleCech_incl_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:05:20.278594+00:00
-- url     : https://prove2.me/submissions/ad58f7b6-5c43-4621-baa0-ed5d0f9c5542

import Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section DoubleCechInclQIProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- **Double-Čech Quasi-Isomorphism:** On a separated `K`-scheme, `C(U) → Tot(E(U, V))` is a
quasi-isomorphism (every column is exact by `cechAugExact_of_affine` on each affine `U_α`). -/
theorem doubleCechIncl_isQuasiIso [X.IsSeparated] (U V : FinAffineCover X) :
    (doubleCechIncl sX U V).IsQuasiIso := by
  have hcolExact : ∀ {p a : ℕ} (α : Fin (a + 1) → Fin U.m),
      CechAugExact sX (fun j => U.inter α ⊓ V.open_ j) (U.inter α) (fun _ => inf_le_left) p := by
    intro p a α
    have hcov : ⨆ j : Fin V.m, (U.inter α ⊓ V.open_ j) = U.inter α := by
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin V.m, U.inter α ⊓ V.open_ j) ↔ x ∈ U.inter α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      refine ⟨fun ⟨_, h1, _⟩ => h1, fun hx => ?_⟩
      have hxV : x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
      rw [Opens.mem_iSup] at hxV
      obtain ⟨j, hj⟩ := hxV
      exact ⟨j, hx, hj⟩
    have haff : ∀ j, IsAffineOpen (U.inter α ⊓ V.open_ j) := fun j =>
      (U.inter_isAffine α).inf (V.isAffine j)
    exact cechAugExact_of_affine sX (U.inter_isAffine α) (fun j => U.inter α ⊓ V.open_ j)
      haff hcov p
  refine (doubleCechBicomplex sX U V).augToTot_isQuasiIso
    (fun r => (cechDeRhamBicomplex sX U).totObj r)
    (fun r => (cechDeRhamBicomplex sX U).totD r)
    (fun r => (cechDeRhamBicomplex sX U).totD_comp_totD r)
    (doubleCechAugLin sX U V) _ _ ?_ ?_ ?_
  · -- Column augmentation injective
    intro r c₁ c₂ hEq
    funext p a h α
    refine (hcolExact α).inj ?_
    funext β
    have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hEq p) a) h) α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
    change deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₁ p a h α)) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₂ p a h α)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · -- Exactness at `b = 0`
    intro r y hy
    have hpt : ∀ (p a : ℕ) (h : PLift (p + a = r)) (α : Fin (a + 1) → Fin U.m),
        ∃ x : deRhamSec sX (U.inter α) p,
          ∀ β : Fin 1 → Fin V.m, deRhamSecRes sX inf_le_left p x = y p a h α β := by
      intro p a h α
      let fam := fun j => U.inter α ⊓ V.open_ j
      let yα : cechObj sX fam p 0 := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p (y p a h α β)
      have hyα : cechDiff sX fam p 0 yα = 0 := by
        funext β
        have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hy p) a) h) α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter fam β) p)
        rw [← h1]
        change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove))) p
                (y p a h α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (y p a h α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hcolExact α).exact0 yα hyα
      refine ⟨x, fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p)
        (congrFun hx β)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (deRhamSecRes sX _ p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (y p a h α β)) at hβ
      simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
    choose c hc using hpt
    exact ⟨c, by funext p a h α β; exact hc p a h α β⟩
  · -- Exactness at `b + 1`
    intro r b y hy
    have hpt : ∀ (p a : ℕ) (h : PLift (p + a = r)) (α : Fin (a + 1) → Fin U.m),
        ∃ zα : (β : Fin (b + 1) → Fin V.m) → deRhamSec sX (U.inter α ⊓ V.inter β) p,
          ∀ β : Fin (b + 2) → Fin V.m,
            ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (zα (β ∘ j.succAbove)) = y p a h α β := by
      intro p a h α
      let fam := fun j => U.inter α ⊓ V.open_ j
      let yα : cechObj sX fam p (b + 1) := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p (y p a h α β)
      have hyα : cechDiff sX fam p (b + 1) yα = 0 := by
        funext β
        have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hy p) a) h) α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter fam β) p)
        rw [← h1]
        change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove))) p
                (y p a h α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (y p a h α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨z', hz'⟩ := (hcolExact α).exactSucc b yα hyα
      refine ⟨fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p (z' β),
        fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p)
        (congrFun hz' β)
      have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (cechDiff sX fam p b z' β) = y p a h α β := by
        simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
      rw [← hβ']
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove)).symm) p
              (z' (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p (z' (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨z, by funext p a h α β; exact hz p a h α β⟩

end DoubleCechInclQIProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry

universe u

theorem solution {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated]
    (U V : HodgeComputer.CechDeRham.FinAffineCover X) :
    (HodgeComputer.CechDeRham.doubleCechIncl sX U V).IsQuasiIso :=
  HodgeComputer.CechDeRham.doubleCechIncl_isQuasiIso sX U V
