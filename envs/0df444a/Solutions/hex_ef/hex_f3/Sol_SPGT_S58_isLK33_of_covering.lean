-- Prove2me | solution 1 for SPGT.S58.isLK33_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:35.147226+00:00
-- url     : https://prove2.me/submissions/0f8fb90c-ac29-4180-ab2a-5acc5c38203f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) (hK : IsK33App J R)
    (hcov : ∀ x, x ∈ appVerts J R) : IsLK33 G := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  obtain ⟨⟨φ⟩, hlen⟩ := hK
  have memrev : ∀ u v, J.Adj u v → ∀ y, y ∈ R v u ↔ y ∈ R u v := by
    intro u v huv y; rw [(h1 u v huv).2, List.mem_reverse]
  have mem1 : ∀ u v, J.Adj u v → ∀ y z, y ∈ R u v → z ∈ R u v → y = z := by
    intro u v huv y z hy hz
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hlen u v huv)
    rw [hx, List.mem_singleton] at hy hz
    rw [hy, hz]
  have head1 : ∀ u v, J.Adj u v → ∀ y, y ∈ R u v → (R u v).head? = some y := by
    intro u v huv y hy
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hlen u v huv)
    rw [hx, List.mem_singleton] at hy
    rw [hx, hy]; rfl
  have edge_eq : ∀ y u v u' v', J.Adj u v → J.Adj u' v' → y ∈ R u v → y ∈ R u' v' →
      s(u, v) = s(u', v') := by
    intro y u v u' v' huv huv' hy hy'
    by_contra hs
    exact h2 u v u' v' huv huv' hs y hy hy'
  choose a b hab hya using hcov
  have endp : ∀ y w, w = a y ∨ w = b y → ∃ p, J.Adj w p ∧ y ∈ R w p ∧ s(a y, b y) = s(w, p) := by
    intro y w hw
    rcases hw with rfl | rfl
    · exact ⟨b y, hab y, hya y, rfl⟩
    · exact ⟨a y, (hab y).symm, (memrev _ _ (hab y) y).mpr (hya y), Sym2.eq_swap⟩
  let g : V → K33.edgeSet := fun y => ⟨s(φ (a y), φ (b y)), φ.map_adj_iff.mpr (hab y)⟩
  have ginj : Function.Injective g := by
    intro y z hyz
    have h := congrArg Subtype.val hyz
    simp only [g] at h
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' := φ.injective ha; have hb' := φ.injective hb
      have hz := hya z; rw [← ha', ← hb'] at hz
      exact mem1 _ _ (hab y) y z (hya y) hz
    · have ha' := φ.injective ha; have hb' := φ.injective hb
      have hz := hya z; rw [← ha', ← hb'] at hz
      exact mem1 _ _ (hab y) y z (hya y) ((memrev _ _ (hab y) z).mp hz)
  have gsurj : Function.Surjective g := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h p q =>
      have hpq : J.Adj (φ.symm p) (φ.symm q) := by
        rw [← φ.map_adj_iff]; simpa using he
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hlen _ _ hpq)
      have hxm : x ∈ R (φ.symm p) (φ.symm q) := by rw [hx]; exact List.mem_singleton_self x
      refine ⟨x, Subtype.ext ?_⟩
      have := edge_eq x _ _ _ _ (hab x) hpq (hya x) hxm
      simp only [g]
      rcases Sym2.eq_iff.mp this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; simp
      · rw [h1', h2']; simp [Sym2.eq_swap]
  refine ⟨(Equiv.ofBijective g ⟨ginj, gsurj⟩), ?_⟩
  intro y z
  show K33.lineGraph.Adj (g y) (g z) ↔ G.Adj y z
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    have hyz : y ≠ z := fun h => hne (by rw [h])
    simp only [g, Sym2.mem_iff] at hv1 hv2
    obtain ⟨w, hwy, hwz⟩ : ∃ w, (w = a y ∨ w = b y) ∧ (w = a z ∨ w = b z) := by
      refine ⟨φ.symm v, ?_, ?_⟩
      · rcases hv1 with rfl | rfl <;> simp
      · rcases hv2 with rfl | rfl <;> simp
    obtain ⟨p, hwp, hyp, hsy⟩ := endp y w hwy
    obtain ⟨q, hwq, hzq, hsz⟩ := endp z w hwz
    have hpq : p ≠ q := by
      rintro rfl
      exact hyz (mem1 _ _ hwp y z hyp hzq)
    exact (h4 w p q hwp hwq hpq y hyp z hzq).mpr ⟨head1 _ _ hwp y hyp, head1 _ _ hwq z hzq⟩
  · intro hadj
    refine ⟨fun h => G.ne_of_adj hadj (ginj h), ?_⟩
    by_contra hno
    push Not at hno
    apply h3 (a y) (b y) (a z) (b z) (hab y) (hab z) ?_ ?_ ?_ ?_ y (hya y) z (hya z) hadj
    · intro h; exact hno (φ (a y)) (by simp [g]) (by simp [g, h])
    · intro h; exact hno (φ (a y)) (by simp [g]) (by simp [g, h])
    · intro h; exact hno (φ (b y)) (by simp [g]) (by simp [g, h])
    · intro h; exact hno (φ (b y)) (by simp [g]) (by simp [g, h])
