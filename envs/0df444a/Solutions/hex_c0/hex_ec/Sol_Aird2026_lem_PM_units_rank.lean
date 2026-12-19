-- Prove2me | solution 1 for Aird2026.lem_PM_units_rank
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:39:23.180924+00:00
-- url     : https://prove2.me/submissions/b1dcd8c3-f872-48b5-a78b-5f7e7ef02626

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups
namespace D1

lemma mem_set {G : Type*} [Group G] [Finite G] :
    ∃ k, k ∈ {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤} := by
  classical
  haveI := Fintype.ofFinite G
  exact ⟨_, Finset.univ, rfl, by simp⟩

lemma grank_mono {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (hf : Function.Surjective f) : Aird2026.grank H ≤ Aird2026.grank G := by
  classical
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem (mem_set (G := G))
  unfold Aird2026.grank
  refine le_trans (Nat.sInf_le ⟨S.image f, rfl, ?_⟩) ?_
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hc, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  · rw [← hS]; exact Finset.card_image_le

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PMnm n m)ˣ = Aird2026.grank (Aird2026.PGLnm n m) := by
  haveI : NeZero m := ⟨by omega⟩
  let π : Aird2026.Mnm n m →* Aird2026.PMnm n m := (Aird2026.scalarCon n m).mk'
  have hπ : ∀ A B : Aird2026.Mnm n m, π A = π B ↔ ∃ u : (ZMod m)ˣ, A = (u : ZMod m) • B := by
    intro A B
    exact Con.eq (Aird2026.scalarCon n m)
  have hsurj : Function.Surjective π := Con.mk'_surjective
  haveI : Finite (Aird2026.PMnm n m) := Finite.of_surjective π hsurj
  let φ : Aird2026.GLnm n m →* (Aird2026.PMnm n m)ˣ := Units.map π
  have hφs : Function.Surjective φ := by
    intro v
    obtain ⟨A, hA⟩ := hsurj (v : Aird2026.PMnm n m)
    obtain ⟨B, hB⟩ := hsurj (↑v⁻¹ : Aird2026.PMnm n m)
    have h1 : π (A * B) = π 1 := by
      rw [map_mul, hA, hB, map_one]
      simp
    obtain ⟨u, hu⟩ := (hπ _ _).1 h1
    have h2 : A * ((↑u⁻¹ : ZMod m) • B) = 1 := by
      rw [Matrix.mul_smul, hu, smul_smul]
      simp
    have h3 : ((↑u⁻¹ : ZMod m) • B) * A = 1 := mul_eq_one_comm.1 h2
    refine ⟨⟨A, _, h2, h3⟩, ?_⟩
    ext
    simp [φ, hA]
  have hφk : ∀ g : Aird2026.GLnm n m, φ g = 1 ↔ g ∈ Subgroup.center (Aird2026.GLnm n m) := by
    intro g
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    constructor
    · intro h
      have h' : π (g : Aird2026.Mnm n m) = π 1 := by
        have := congrArg Units.val h
        simpa [φ] using this
      obtain ⟨u, hu⟩ := (hπ _ _).1 h'
      refine ⟨u, ?_⟩
      ext i j
      have := congrFun (congrFun hu i) j
      simp [Matrix.one_apply] at this
      by_cases hij : i = j
      · subst hij
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, this]
      · simp [Matrix.GeneralLinearGroup.scalar, hij, Matrix.scalar_apply, this]
    · rintro ⟨u, rfl⟩
      ext
      show π _ = π 1
      rw [hπ]
      refine ⟨u, ?_⟩
      ext i j
      by_cases hij : i = j <;> simp [Matrix.GeneralLinearGroup.scalar, hij, Matrix.one_apply]
  haveI : Finite (Aird2026.PGLnm n m) :=
    Finite.of_surjective (Matrix.ProjGenLinGroup.mk : Aird2026.GLnm n m →* _)
      Matrix.ProjGenLinGroup.mk_surjective
  let f : Aird2026.PGLnm n m →* (Aird2026.PMnm n m)ˣ :=
    QuotientGroup.lift (Subgroup.center (Aird2026.GLnm n m)) φ (fun g hg => (hφk g).2 hg)
  have hfs : Function.Surjective f := by
    intro v
    obtain ⟨g, hg⟩ := hφs v
    exact ⟨Matrix.ProjGenLinGroup.mk g, hg⟩
  have hfi : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    induction x using Matrix.ProjGenLinGroup.induction_on with
    | mk g =>
      have : φ g = 1 := hx
      simpa using (Matrix.ProjGenLinGroup.mk_eq_one).2 ((hφk g).1 this)
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  apply le_antisymm
  · exact grank_mono (G := Aird2026.PGLnm n m) f hfs
  · exact grank_mono (G := (Aird2026.PMnm n m)ˣ) e.symm.toMonoidHom e.symm.surjective

end D1

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PMnm n m)ˣ = Aird2026.grank (Aird2026.PGLnm n m) :=
  D1.main n m hn hm
