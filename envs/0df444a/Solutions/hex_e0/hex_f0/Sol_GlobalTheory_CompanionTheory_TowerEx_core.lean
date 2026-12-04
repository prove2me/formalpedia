-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:13.934715+00:00
-- url     : https://prove2.me/submissions/492029d4-7a33-48b2-9a1b-92a5f95da432

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_38.hex_c2.Thm_GlobalTheory_CompanionTheory_TowerEx_compl_factor
import Theorems.hex_58.hex_f1.Thm_GlobalTheory_CompanionTheory_TowerEx_isUnit_of_complete
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution {p : ℕ} (hp : p ≠ 0) {O R Λ : Type} [CommRing O] [CommRing R] [CommRing Λ] {a : O →+* R} {d : ℕ}
    {T : Fin d → Rˣ} (het : (MvPolynomial.eval₂Hom a fun k => (T k : R)).Etale)
    {π : Λ} {κf : O →+* Λ ⧸ Ideal.span {π}} (L : Lift a (fun k => (T k : R)) Λ (Ideal.span {π}) κf)
    (X : RootExt p L.D L.t) {S : Type} [CommRing S] {g : X.E →+* S}
    (hc : CrystallineSemistableComparison.D.IsCompl (algebraMap L.D X.E (L.i π)) g)
    {U : Type} [CommRing U] {J : Ideal U} (hJ : EtLift J)
    (aq : S →+* U ⧸ J) (hker : RingHom.ker aq = Ideal.span {g (algebraMap L.D X.E (L.i π))})
    (sh : S → U) (hsh : ∀ z, aq z = Ideal.Quotient.mk J (sh z))
    (oc : O →+* U) (hoc : ∀ o x, Ideal.Quotient.mk (Ideal.span {π}) x = κf o →
      aq (g (algebraMap L.D X.E (L.i x))) = Ideal.Quotient.mk J (oc o)) :
    ∃ (c : Fin d → ℕ → Sˣ) (gT : R →+* U), (∀ k m, c k (m + 1) ^ p = c k m) ∧ gT.comp a = oc ∧
      (∀ k, sh (c k 0) = gT (T k)) ∧
      ∀ (B : Type) [CommRing B] (o : Λ →+* B) (g' : R →+* B) (ρ : Fin d → ℕ → B), o π = 0 →
        (∀ o' x, Ideal.Quotient.mk (Ideal.span {π}) x = κf o' → g' (a o') = o x) →
        (∀ k, ρ k 0 = g' (T k)) → (∀ k m, ρ k (m + 1) ^ p = ρ k m) →
        ∃! f : S →+* B, f.comp ((g.comp (algebraMap L.D X.E)).comp L.i) = o ∧
          (∀ r z, sh z - gT r ∈ J → f z = g' r) ∧ ∀ k m, f (c k m) = ρ k m := by
  set gD : L.D →+* S := g.comp (algebraMap L.D X.E) with hgD
  have hgDa : ∀ z, gD z = g (algebraMap L.D X.E z) := fun _ => rfl
  set ϖ : S := g (algebraMap L.D X.E (L.i π)) with hϖ
  have hϖD : gD (L.i π) = ϖ := rfl
  have hIm : (Ideal.span {π}).map L.i = Ideal.span {L.i π} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hle : (Ideal.span {π}).map L.i ≤ (Ideal.span {ϖ}).comap gD := by
    rw [hIm, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hϖD]
    exact Ideal.mem_span_singleton_self _
  have hu0 : ∀ k, IsUnit (g (X.r k 0)) := by
    intro k
    have h1 : IsUnit (Ideal.Quotient.mk ((Ideal.span {π}).map L.i) (L.t k)) := by
      rw [← L.hT k]
      exact (T k).isUnit.map L.j
    have h2 := h1.map (Ideal.quotientMap _ gD hle)
    rw [Ideal.quotientMap_mk] at h2
    rw [X.r_zero k]
    exact isUnit_of_complete hc.compl h2
  have hpow : ∀ k m, g (X.r k m) ^ p ^ m = g (X.r k 0) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_mul, ← map_pow, X.r_succ, ih]
  have hu : ∀ k m, IsUnit (g (X.r k m)) := fun k m => by
    have := hu0 k
    rw [← hpow k m] at this
    exact (isUnit_pow_iff (pow_ne_zero m hp)).1 this
  choose c hcv using fun k m => (hu k m)
  have hker0 : ∀ z ∈ (Ideal.span {π}).map L.i, (aq.comp gD) z = 0 := by
    intro z hz
    have h1 := hle hz
    rw [Ideal.mem_comap] at h1
    have h2 : gD z ∈ RingHom.ker aq := by rw [hker]; exact h1
    exact h2
  let lf : L.D ⧸ (Ideal.span {π}).map L.i →+* U ⧸ J := Ideal.Quotient.lift _ (aq.comp gD) hker0
  have hlf : ∀ z, lf (Ideal.Quotient.mk _ z) = aq (gD z) := fun z => Ideal.Quotient.lift_mk _ _ _
  let f0 : MvPolynomial (Fin d) O →+* U := MvPolynomial.eval₂Hom oc fun k => sh (c k 0)
  let g0 : R →+* U ⧸ J := lf.comp L.j
  have hcomp : g0.comp (MvPolynomial.eval₂Hom a fun k => (T k : R)) = (Ideal.Quotient.mk J).comp f0 := by
    apply MvPolynomial.ringHom_ext
    · intro o
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (κf o)
      simp only [RingHom.comp_apply, f0, g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [L.hj o x hx, hlf]
      exact hoc o x hx
    · intro k
      simp only [RingHom.comp_apply, f0, g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [L.hT k, hlf, ← hsh, hcv k 0, X.r_zero k]
      rfl
  obtain ⟨gT, ⟨h1, h2⟩, -⟩ := hJ _ _ _ het f0 g0 hcomp
  have hmkT : ∀ r, Ideal.Quotient.mk J (gT r) = lf (L.j r) := fun r => RingHom.congr_fun h2 r
  have key : ∀ z r, Ideal.Quotient.mk ((Ideal.span {π}).map L.i) z = L.j r →
      aq (gD z) = Ideal.Quotient.mk J (gT r) := fun z r h => by
    rw [hmkT, ← h, hlf]
  refine ⟨c, gT, ?_, ?_, ?_, ?_⟩
  · intro k m
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hcv, hcv, ← map_pow, X.r_succ]
  · ext o
    have := RingHom.congr_fun h1 (MvPolynomial.C o)
    simpa [f0] using this
  · intro k
    have := RingHom.congr_fun h1 (MvPolynomial.X k)
    simpa [f0] using this.symm
  intro B _ o g' ρ ho hcp h0 hs
  have hkill : ∀ x ∈ Ideal.span {π}, o x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, ho, mul_zero]
  obtain ⟨fD, ⟨hD1, hD2⟩, hDu⟩ := L.univ B o g' hkill hcp
  have hDt : ∀ k, ρ k 0 = fD (L.t k) := fun k => by
    rw [h0, hD2 (T k) (L.t k) (L.hT k).symm]
  obtain ⟨fE, ⟨hE1, hE2⟩, hEu⟩ := X.univ B fD ρ hDt hs
  have hEa : ∀ z, fE (algebraMap L.D X.E z) = fD z := fun z => RingHom.congr_fun hE1 z
  have hDi : ∀ x, fD (L.i x) = o x := fun x => RingHom.congr_fun hD1 x
  have hEπ : fE (algebraMap L.D X.E (L.i π)) = 0 := by rw [hEa, hDi, ho]
  obtain ⟨f, ⟨hf1, hf2⟩, hfu⟩ := compl_factor hc fE hEπ
  have hfg : ∀ z, f (g z) = fE z := fun z => RingHom.congr_fun hf1 z
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext x
    simp only [RingHom.comp_apply, hgD, hfg, hEa, hDi]
  · intro r z hz
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (L.j r)
    have e1 : aq z = aq (gD w) := by
      rw [key w r hw, hsh]
      exact Ideal.Quotient.eq.2 hz
    have e2 : z - gD w ∈ Ideal.span {ϖ} := by
      rw [← hker, RingHom.mem_ker, map_sub, e1, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 e2
    have e3 : z = gD w + y * ϖ := by rw [hy]; ring
    rw [e3, map_add, map_mul, hf2, mul_zero, add_zero, hgDa, hfg, hEa]
    exact hD2 r w hw
  · intro k m
    rw [hcv, hfg, hE2]
  · rintro f' ⟨k1, k2, k3⟩
    have k1' : ∀ x, f' (gD (L.i x)) = o x := fun x => RingHom.congr_fun k1 x
    have hD' : (f'.comp gD) = fD := hDu _ ⟨RingHom.ext k1', fun r z hz => by
      refine k2 r (gD z) ?_
      have := key z r hz
      rw [hsh] at this
      exact Ideal.Quotient.eq.1 this⟩
    have hE' : f'.comp g = fE := hEu _ ⟨hD', fun k m => by
      rw [RingHom.comp_apply, ← hcv, k3]⟩
    exact hfu f' ⟨hE', (k1' π).trans ho⟩
end GlobalTheory.CompanionTheory.TowerEx
