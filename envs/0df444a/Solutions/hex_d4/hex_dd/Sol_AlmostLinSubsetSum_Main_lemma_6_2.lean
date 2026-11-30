-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:13:30.56496+00:00
-- url     : https://prove2.me/submissions/4435019f-9105-48b2-a844-82d42e88d1d9

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

open AlmostLinSubsetSum.Main

private theorem box_compact {d : ℕ} (q : Fin d → ℝ) : IsCompact (box q) := by
  have he : box q = Set.pi Set.univ (fun i => Set.Icc (-q i) (q i)) := by
    ext x
    simp [box, abs_le, Pi.le_def, forall_and]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem zonotope_compact_convex {ι : Type*} {d : ℕ} (I : Finset ι) (v : ι → Fin d → ℝ) :
    IsCompact (zonotope I v) ∧ Convex ℝ (zonotope I v) := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (Fin d → ℝ) := ∑ i : I, (LinearMap.proj i).smulRight (v i)
  have hL (c : I → ℝ) : L c = ∑ i : I, c i • v i := by simp [L]
  let B := Set.Icc (0 : I → ℝ) 1
  have hB : IsCompact B := by
    have he : B = Set.pi Set.univ (fun _ : I => Set.Icc (0 : ℝ) 1) := by
      ext c
      simp [B, Pi.le_def]
    rw [he]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have he : zonotope I v = L '' B := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => c i, ⟨fun i => (hc i i.2).1, fun i => (hc i i.2).2⟩, ?_⟩
      rw [hL]
      exact I.sum_coe_sort (fun i => c i • v i)
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => if h : i ∈ I then c ⟨i, h⟩ else 0, ?_, ?_⟩
      · intro i hi
        simpa [hi] using And.intro (hc.1 ⟨i, hi⟩) (hc.2 ⟨i, hi⟩)
      · rw [hL]
        rw [← I.sum_coe_sort (fun i => (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i)]
        exact Finset.sum_congr rfl (fun i _ => by simp [i.2])
  rw [he]
  exact ⟨hB.image L.continuous_of_finiteDimensional, (convex_Icc _ _).linear_image L⟩

private theorem realMap_zonotope {ι : Type*} {d r : ℕ} (I : Finset ι) (u : ι → Fin r → ℤ)
    (v : ι → Fin d → ℤ) (F : Matrix (Fin d) (Fin r) ℤ)
    (hFu : ∀ i ∈ I, F.mulVec (u i) = v i) :
    realMap F '' zonotope I (fun i => toReal (u i)) = zonotope I (fun i => toReal (v i)) := by
  let L := Matrix.toLin' (F.map (fun x : ℤ => (x : ℝ)))
  have hL (x : Fin r → ℝ) : L x = realMap F x := Matrix.toLin'_apply _ _
  have hv (i : ι) (hi : i ∈ I) : L (toReal (u i)) = toReal (v i) := by
    rw [hL, ← hFu i hi]
    ext j
    simp [realMap, toReal, Matrix.mulVec, dotProduct]
  have hsum (c : ι → ℝ) : realMap F (∑ i ∈ I, c i • toReal (u i)) =
      ∑ i ∈ I, c i • toReal (v i) := by
    rw [← hL, map_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [map_smul, hv i hi])
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, hsum c⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hsum c⟩

theorem solution {ι : Type*} [DecidableEq ι] {d r : ℕ} (q : Fin d → ℝ) (hq : ∀ j, 1 ≤ q j)
    (τ : ℕ) (hτ : 1 ≤ τ) (η : ℝ) (hη : 0 < η)
    (v : ι → Fin d → ℤ) (u : ι → Fin r → ℤ) (F : Matrix (Fin d) (Fin r) ℤ)
    (IR IG : Finset ι) (hdisj : Disjoint IR IG)
    (hFu : ∀ i ∈ IG, F.mulVec (u i) = v i)
    (hvR : ∀ i ∈ IR, toReal (v i) ∈ box q)
    (hR : (IR.card : ℝ) ≤ η * τ / 2)
    (t₀ : Fin d → ℤ)
    (hint : AlmostLinSubsetSum.Main.translate (toReal t₀) (dilate (8 * η * τ) (box q)) ⊆
      zonotope (IR ∪ IG) (fun i => toReal (v i))) :
    AlmostLinSubsetSum.Main.translate (toReal t₀) (dilate (6 * η * τ) (box q)) ⊆
      realMap F '' zonotope IG (fun i => toReal (u i)) := by
  rw [realMap_zonotope IG u v F hFu]
  rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
  by_contra hxC
  obtain ⟨hcomp, hconv⟩ := zonotope_compact_convex IG (fun i => toReal (v i))
  obtain ⟨l, bound, hsep, hxL⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hxC
  have hz : (0 : Fin d → ℝ) ∈ box q := by
    intro j
    simpa using (zero_le_one.trans (hq j))
  obtain ⟨b, hb, hbmax⟩ := (box_compact q).exists_isMaxOn ⟨0, hz⟩ l.continuous.continuousOn
  have hbn : 0 ≤ l b := by simpa using hbmax hz
  let ρ : ℝ := η * τ
  have hρ : 0 ≤ ρ := by positivity
  have hw' : (3 / 4 : ℝ) • w + (1 / 4 : ℝ) • b ∈ box q := by
    intro j
    change |(3 / 4 : ℝ) * w j + (1 / 4 : ℝ) * b j| ≤ q j
    have hwj := abs_le.mp (hw j)
    have hbj := abs_le.mp (hb j)
    exact abs_le.mpr ⟨by linarith [hwj.1, hbj.1], by linarith [hwj.2, hbj.2]⟩
  have hout : x + (2 * ρ) • b ∈
      AlmostLinSubsetSum.Main.translate (toReal t₀) (dilate (8 * η * τ) (box q)) := by
    refine ⟨_, ⟨_, hw', rfl⟩, ?_⟩
    rw [← hx]
    ext j
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ]
    ring
  obtain ⟨c, hc, hcSum⟩ := hint hout
  let cG := ∑ i ∈ IG, c i • toReal (v i)
  let cR := ∑ i ∈ IR, c i • toReal (v i)
  have hG : cG ∈ zonotope IG (fun i => toReal (v i)) :=
    ⟨c, fun i hi => hc i (Finset.mem_union_right _ hi), rfl⟩
  have hRbound : l cR ≤ ρ / 2 * l b := by
    have hpoint (i : ι) (hi : i ∈ IR) : c i * l (toReal (v i)) ≤ l b := by
      have hci := hc i (Finset.mem_union_left _ hi)
      have hli : l (toReal (v i)) ≤ l b := hbmax (hvR i hi)
      exact (mul_le_mul_of_nonneg_left hli hci.1).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hci.2) hbn])
    calc
      l cR = ∑ i ∈ IR, c i * l (toReal (v i)) := by simp [cR, map_sum]
      _ ≤ ∑ _i ∈ IR, l b := Finset.sum_le_sum hpoint
      _ = (IR.card : ℝ) * l b := by simp [nsmul_eq_mul]
      _ ≤ ρ / 2 * l b := mul_le_mul_of_nonneg_right hR hbn
  rw [Finset.sum_union hdisj] at hcSum
  have hval := congrArg l hcSum
  change l (x + (2 * ρ) • b) = l (cR + cG) at hval
  simp only [map_add, map_smul, smul_eq_mul] at hval
  have hρb := mul_nonneg hρ hbn
  linarith [hsep cG hG]
