-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:53:41.146525+00:00
-- url     : https://prove2.me/submissions/e7088413-1ad3-4d3e-a3e1-b6f04ff64394

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Theorems.hex_07.hex_61.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_pre_public
import Theorems.hex_3b.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_stdeuler_aux
import Theorems.hex_b9.hex_17.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_stdeuler_cech

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma cechDiff_eq_zero_of_apply_eq_zero_P3 {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {m : ℕ} {V : Fin m → X.Opens} {p q : ℕ} {c : cechObj sX V p q}
    (hc : ∀ α, c α = 0) (α : Fin (q + 2) → Fin m) :
    cechDiff sX V p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

private lemma totD6_eq_zero_of_bidegree_33 {X : Scheme.{0}} {sX : X ⟶ SpecK} (C : FinAffineCover X)
    (c : (cechDeRhamBicomplex sX C).totObj 6)
    (hzero : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)), ¬ (p = 3 ∧ q = 3) → ∀ α, c p q hpq α = 0)
    (h43 : ∀ α, deRhamDiff K (Sec sX (opensInter C.open_ α)) 3 (c 3 3 ⟨rfl⟩ α) = 0)
    (h34 : ∀ α, cechDiff sX C.open_ 3 3 (c 3 3 ⟨rfl⟩) α = 0) :
    (cechDeRhamBicomplex sX C).totD 6 c = 0 := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43c : p = 4 ∧ q = 3
  · rcases h43c with ⟨rfl, rfl⟩
    funext α
    have h0c : cechDiff sX C.open_ 4 2 (c 4 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero_P3 (hzero ⟨rfl⟩ (by decide)) α
    change deRhamDiff K (Sec sX (opensInter C.open_ α)) 3 (c 3 3 ⟨rfl⟩ α) +
      (-1 : ℤ) ^ (4 : ℕ) • cechDiff sX C.open_ 4 2 (c 4 2 ⟨rfl⟩) α = 0
    rw [h0c, smul_zero, add_zero]
    exact h43 α
  · by_cases h34c : p = 3 ∧ q = 4
    · rcases h34c with ⟨rfl, rfl⟩
      funext α
      have h0 : c 2 4 ⟨rfl⟩ α = 0 := hzero ⟨rfl⟩ (by decide) α
      change deRhamDiff K (Sec sX (opensInter C.open_ α)) 2 (c 2 4 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (3 : ℕ) • cechDiff sX C.open_ 3 3 (c 3 3 ⟨rfl⟩) α = 0
      rw [h0, map_zero, zero_add, h34 α, smul_zero]
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sX C.open_ 0 q' (c 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (hzero ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sX (opensInter C.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sX C.open_ 0 q' (c 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : c p' 0 ⟨by omega⟩ α = 0 := hzero ⟨by omega⟩ (by omega) α
          change deRhamDiff K (Sec sX (opensInter C.open_ α)) p' (c p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 3 ∧ q' + 1 = 3) := fun h => h43c ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 3 ∧ q' = 3) := fun h => h34c ⟨h.1, by omega⟩
          have hb1 : c p' (q' + 1) ⟨by omega⟩ α = 0 := hzero ⟨by omega⟩ h1 α
          have hb2c : cechDiff sX C.open_ (p' + 1) q' (c (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (hzero ⟨by omega⟩ h2) α
          change deRhamDiff K (Sec sX (opensInter C.open_ α)) p' (c p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sX C.open_ (p' + 1) q' (c (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

private lemma stdEulerCocycle_apply_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ}
    (hpq : PLift (p + q = 6)) (hne : ¬ (p = 3 ∧ q = 3)) (α : Fin (q + 1) → Fin p3StdCover.m) :
    stdEulerCocycle N e p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.stdEulerCocycle_apply_eq_zero_of_ne N e hpq hne α
private lemma totDiff_omegaP3_P3_of_isLocalization (k : Fin 4) {W : P3_K.Opens} (hW : W ≤ p3Open k)
    (g : Sec sP3 (p3Open k))
    (hloc : letI : Algebra (Sec sP3 (p3Open k)) (Sec sP3 W) := (secRes sP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sP3 W)) (c : Sec sP3 W) :
    deRhamTotalDiff K (Sec sP3 W) (c • (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.totDiff_omegaP3_P3_of_isLocalization k hW g hloc c
private lemma p3StdCover_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    ∃ g : Sec sP3 (p3Open (α 0)),
      letI : Algebra (Sec sP3 (p3Open (α 0))) (Sec sP3 (opensInter p3StdCover.open_ α)) :=
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 (opensInter p3StdCover.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.p3StdCover_opensInter_isLocalization α

private lemma stdEulerCocycle_apply_33 (N : ℕ) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    stdEulerCocycle N e 3 3 ⟨rfl⟩ α =
      stdEulerScalar N e (α 0) (opensInter_le p3StdCover.open_ α 0) α •
        deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 (α 0)) :=
  congrFun (dif_pos (⟨rfl, rfl⟩ : 3 = 3 ∧ 3 = 3)) α

theorem stdEulerCocycle_closed {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    (cechDeRhamBicomplex sP3 p3StdCover).totD 6 (stdEulerCocycle N e) = 0 := by
  refine totD6_eq_zero_of_bidegree_33 p3StdCover (stdEulerCocycle N e)
    (fun hpq hne α => stdEulerCocycle_apply_eq_zero_of_ne N e hpq hne α) ?_
    (fun α => HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_cech.stdEulerCocycle_cech_34 hN e he α)
  intro α
  apply Subtype.ext
  rw [stdEulerCocycle_apply_33 N e α]
  obtain ⟨g, hloc⟩ := p3StdCover_opensInter_isLocalization α
  exact totDiff_omegaP3_P3_of_isLocalization (α 0) _ g hloc _

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3PublicBundle where
  omegaTK_comp_sTK_P3 := FptGysinBindP3.omegaTK_comp_sTK_P3_geom
  gensArtR1_homog := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.gensArtR1_homog
  r1OneFormCocycle_eq_zero_of_ne := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.r1OneFormCocycle_eq_zero_of_ne
  r1OneFormCocycle_apply_eq_zero_of_ne := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.r1OneFormCocycle_apply_eq_zero_of_ne
  r1OneFormCocycle_closed := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.r1OneFormCocycle_closed
  sum_diagExpP3 := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.sum_diagExpP3
  isUnit_p3Coord_on_inter := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.isUnit_p3Coord_on_inter
  stdEulerCocycle_eq_zero_of_ne := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.stdEulerCocycle_eq_zero_of_ne
  stdEulerCocycle_apply_eq_zero_of_ne := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.stdEulerCocycle_apply_eq_zero_of_ne
  stdEulerCocycle_closed := FptGysinBindP3.stdEulerCocycle_closed
  stdEulerCocycle_apply_id_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.stdEulerCocycle_apply_id_eq
