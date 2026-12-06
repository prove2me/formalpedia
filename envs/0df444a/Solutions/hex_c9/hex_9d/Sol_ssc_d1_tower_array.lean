-- Prove2me | solution 1 for ssc_d1_tower_array
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:33.076962+00:00
-- url     : https://prove2.me/submissions/8dabfba1-3718-47f2-ba30-091905e61acf

import Theorems.hex_ba.hex_ef.Thm_ssc_d1_array_quotient
private theorem normalSum {R : Type} [CommRing R] [Nontrivial R] (m : Polynomial R) (mon : m.Monic) {d : ℕ} (deg : m.natDegree=d+1)
    (x : AdjoinRoot m) :
    (∑ i : Fin (d+1), AdjoinRoot.of m (((AdjoinRoot.modByMonicHom mon) x).coeff i.val) * (AdjoinRoot.root m)^i.val)=x := by
  let P := (AdjoinRoot.modByMonicHom mon) x
  have ne : m≠1 := by intro e; simp [e] at deg
  have size : P.natDegree<d+1 := by
    rw [←deg]
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
    unfold P
    rw [AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.natDegree_modByMonic_lt q mon ne
  calc
    _ = (Finset.range (d+1)).sum (fun i => AdjoinRoot.of m (P.coeff i)*(AdjoinRoot.root m)^i) :=
      Fin.sum_univ_eq_sum_range _ (d+1)
    _ = P.eval₂ (AdjoinRoot.of m) (AdjoinRoot.root m) := (Polynomial.eval₂_eq_sum_range' _ size _).symm
    _ = AdjoinRoot.mk m P := AdjoinRoot.aeval_eq P
    _ = _ := AdjoinRoot.mk_leftInverse mon x

@[simp] private theorem readOfFn {X : Type} {n : ℕ} (f : Fin n → X) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_
  simp

@[simp] private theorem readRepeat {X : Type} {n : ℕ} (x : X) (i : Fin n) : (Vector.replicate n x).get i=x := by
  change (Vector.replicate n x)[i.val]=_
  simp

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d t p : ℕ) (deg : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p))) :
    let code := Ssc.D1.RingCode.tower (t:=t) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
    let write := Ssc.D1.RingCode.encodeTower d t mon p
    code.Correct read ∧ (∀ x, read (write x)=x) ∧ ∀ x y, read (code.mul (write x) (write y))=x*y := by
  classical
  let _ : Fact (1<2^p) := ⟨Nat.one_lt_pow hp.ne' (by decide)⟩
  let m := Ssc.D1.integralModulus f (ZMod (2^p))
  have mm : m.Monic := mon.map _
  have md : m.natDegree=d+1 := (mon.natDegree_map _).trans deg
  let _ : Nontrivial (AdjoinRoot m) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro top
    have one := mm.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp top)
    simp [one] at md
  let v := (Polynomial.X : Polynomial (AdjoinRoot m))^(t+1)
  let u := AdjoinRoot.root m
  let w := AdjoinRoot.root v
  let φ := AdjoinRoot.of m
  let ψ := AdjoinRoot.of v
  let scalar := Ssc.D1.RingCode.residues p
  let first := scalar.quotient low
  let read1 := Ssc.D1.RingCode.evaluate (n:=d+1) φ u
  let read2 := fun row => ψ (read1 row)
  have scalarOK : scalar.Correct φ := ⟨map_zero _,map_add _,map_sub _,map_mul _⟩
  have root1 : u^(d+1) = -read1 low := by
    have root := AdjoinRoot.eval₂_root m
    rw [Polynomial.eval₂_eq_sum_range,md,Finset.sum_range_succ] at root
    have lead : m.coeff (d+1)=1 := md ▸ mm.coeff_natDegree
    rw [lead,map_one,one_mul] at root
    have lower : read1 low=(Finset.range (d+1)).sum (fun i => AdjoinRoot.of m (m.coeff i)*u^i) := by
      unfold read1 Ssc.D1.RingCode.evaluate
      calc
        _ = ∑ i : Fin (d+1), AdjoinRoot.of m (m.coeff i.val)*u^i.val := by
          apply Finset.sum_congr rfl
          intro i _
          simp [φ,m,Ssc.D1.integralModulus,coeff]
        _ = _ := Fin.sum_univ_eq_sum_range (fun i => AdjoinRoot.of m (m.coeff i)*u^i) (d+1)
    rw [lower]
    exact eq_neg_of_add_eq_zero_right root
  have ok1 : first.Correct read1 := ssc_d1_array_quotient scalar φ scalarOK low u root1
  have ok2 : first.Correct read2 := by
    obtain ⟨h0,ha,hs,hm⟩ := ok1
    exact ⟨by simp [read2,h0],fun x y => by simp [read2,ha],fun x y => by simp [read2,hs],fun x y => by simp [read2,hm]⟩
  have nilpotent : w^(t+1)=0 := by simpa only [v,w,Polynomial.eval₂_X_pow] using AdjoinRoot.eval₂_root v
  have root2 : w^(t+1) = -Ssc.D1.RingCode.evaluate read2 w (Vector.replicate (t+1) first.zero) := by
    simp [nilpotent,Ssc.D1.RingCode.evaluate,ok2.1]
  have arithmetic := ssc_d1_array_quotient first read2 ok2 (Vector.replicate (t+1) first.zero) w root2
  let encode := Ssc.D1.RingCode.encodeTower d t mon p
  let decode := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
  have inverse (x) : decode (encode x)=x := by
    let P := (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (R:=AdjoinRoot m) (t+1))) x
    change (∑ j : Fin (t+1), ψ (read1 ((encode x).get j))*w^j.val)=_
    calc
      _ = ∑ j : Fin (t+1), ψ (P.coeff j.val)*w^j.val := by
        apply Finset.sum_congr rfl
        intro j _
        have row : read1 ((encode x).get j)=P.coeff j.val := by
          simp only [read1,Ssc.D1.RingCode.evaluate,encode,Ssc.D1.RingCode.encodeTower,readOfFn]
          exact normalSum m mm md (P.coeff j.val)
        rw [row]
      _ = x := normalSum v (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _) x
  exact ⟨arithmetic,inverse,fun x y => (arithmetic.2.2.2 _ _).trans (congrArg₂ (·*·) (inverse x) (inverse y))⟩
