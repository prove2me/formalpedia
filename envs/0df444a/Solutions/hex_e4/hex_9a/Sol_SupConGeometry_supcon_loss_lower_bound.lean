-- Prove2me | solution 1 for SupConGeometry.supcon_loss_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:16:12.511016+00:00
-- url     : https://prove2.me/submissions/2504d5f5-228c-4c4f-a927-b7318996bf43

import Mathlib
import Definitions.hex_65.hex_07.Def_SupConGeometry_Basic

open Finset

namespace SupConGeometry

theorem _root_.solution {N K h b : ℕ} (hK : 2 ≤ K) (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ)
    (Y : Fin N → Fin K) (hY : IsBalanced Y) :
    (∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
        Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
          Real.exp (-((K : ℝ) * ρ ^ 2 / ((K : ℝ) - 1))))) ≤ scLoss Z Y b ∧
    (scLoss Z Y b =
        ∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
          Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
            Real.exp (-((K : ℝ) * ρ ^ 2 / ((K : ℝ) - 1)))) ↔
      ∃ ζ : Fin K → Rep h, (∀ n, Z n = ζ (Y n)) ∧ IsSphereInscribedRegularSimplex ζ ρ) := by
  classical
  by_cases hN : 0 < N
  swap
  · have ez : N = 0 := by omega
    subst N
    haveI : IsEmpty (Sym (Fin 0) b) := ⟨fun B => by
      obtain ⟨i,_⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (B : Multiset (Fin 0)).card by exact B.property.symm ▸ (show 0 < b by omega))
      exact Fin.elim0 i⟩
    simp only [scLoss, Finset.sum_empty, batchCountTotal, Finset.eq_empty_of_isEmpty,
      card_empty, sum_const_zero, Nat.cast_zero, mul_zero, zero_mul, le_refl, true_and, eq_self, true_iff]
    obtain ⟨v,hv⟩ := simplexHelper hK hKh ρ hρ
    exact ⟨v,fun n => Fin.elim0 n,hv⟩
  have outerB := outerHelper hKh hb ρ hρ Z hZ Y
  have innerB := innerHelper hK hKh hb hN ρ hρ Z hZ Y hY
  let x : ℝ := -(K*ρ^2 / (K-1 : ℝ))
  let u (l : ℕ) := (1 / (batchCountTotal Y b l : ℝ)) *
    ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y
  let f (l : ℕ) (v : ℝ) := (l : ℝ) * (batchCountTotal Y b l : ℝ) *
    Real.log ((l:ℝ)-1+((b:ℝ)-l)*Real.exp v)
  change (∑ l ∈ Icc 2 b, f l x) ≤ _ ∧ (_ = (∑ l ∈ Icc 2 b, f l x) ↔ _)
  change (∑ l ∈ Icc 2 b, f l (u l)) ≤ _ ∧ (_ = (∑ l ∈ Icc 2 b, f l (u l)) ↔ _) at outerB
  have hx : x = -((K:ℝ)/(K-1))*ρ^2 := by dsimp [x]; ring
  have strict (l : ℕ) (hl : 2 ≤ l) (hlb : l < b) : StrictMono (f l) := by
    have a : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
    have c : (l:ℝ) < b := by exact_mod_cast hlb
    have d : (0:ℝ) < batchCountTotal Y b l := by exact_mod_cast (innerB l hl hlb).1
    intro s t hst
    apply mul_lt_mul_of_pos_left _ (mul_pos (by linarith) d)
    apply Real.log_lt_log (by positivity : 0 < (l:ℝ)-1+((b:ℝ)-l)*Real.exp s)
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hst) (sub_pos.mpr c)) _
  have leL (l) (hl : l ∈ Icc 2 b) : f l x ≤ f l (u l) := by
    obtain ⟨ha,hb'⟩ := mem_Icc.mp hl
    rcases hb'.lt_or_eq with lt|rfl
    · exact (strict l ha lt).monotone (hx ▸ (innerB l ha lt).2.1)
    · simp [f]
  have bound := sum_le_sum leL
  refine ⟨bound.trans outerB.1, ?_⟩
  let y₀ : Fin K := ⟨0, by omega⟩
  let m := labelCount Y y₀
  have same (y) : labelCount Y y = m :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) ((hY y).trans (hY y₀).symm)
  have mp : 0 < m := by
    have e : K*m = N := hY y₀
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at e
    omega
  have surj (y : Fin K) : ∃ i, Y i = y := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < labelCount Y y from same y ▸ mp)
    exact ⟨i,(mem_filter.mp hi).2⟩
  choose r hr using surj
  have sumrep (v : Fin K → Rep h) (hv : ∀ n, Z n = v (Y n)) :
      ∑ n, Z n = m • ∑ y, v y := by
    rw [← sum_fiberwise univ Y, Finset.smul_sum]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _n ∈ univ.filter (fun n => Y n = y), v y := sum_congr rfl fun n hn => (hv n).trans (congrArg v (mem_filter.mp hn).2)
      _ = _ := by rw [sum_const]; exact congrArg (fun k : ℕ => k • v y) (same y)
  constructor
  · intro eq
    have eqs := bound.antisymm (outerB.1.trans_eq eq)
    have eo := outerB.2.mp (eq.trans eqs)
    have hl : 2 ∈ Icc 2 b := mem_Icc.mpr ⟨le_rfl,by omega⟩
    have he := (sum_eq_sum_iff_of_le leL).mp eqs 2 hl
    have eu := (strict 2 le_rfl (by omega)).injective he
    obtain ⟨hc,hz⟩ := (innerB 2 le_rfl (by omega)).2.2.mp (eu.symm.trans hx)
    let v := fun y => Z (r y)
    have hv (n) : Z n = v (Y n) := hc n _ (hr _).symm
    refine ⟨v,hv,?_,fun y => hZ _,?_⟩
    · rw [sumrep v hv] at hz
      simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero, mp.ne'] using hz
    · obtain ⟨d,hd⟩ := eo.2
      exact ⟨d,fun y z hyz => hd _ _ (by simpa only [hr] using hyz.ne)⟩
  · rintro ⟨v,hv,hz,hn,d,hd⟩
    have hc (n m) (he : Y n = Y m) : Z n = Z m := by rw [hv n,hv m,he]
    have zero : ∑ n, Z n = 0 := by rw [sumrep v hv,hz,smul_zero]
    have eqo := outerB.2.mpr (And.intro (⟨ρ^2,fun n m he => by rw [← hc n m he,real_inner_self_eq_norm_sq,hZ]⟩)
      (⟨d,fun n m he => by
        rw [hv n,hv m]
        rcases lt_or_gt_of_ne he with lt|gt
        · exact hd _ _ lt
        · rw [real_inner_comm]; exact hd _ _ gt⟩))
    refine eqo.trans (sum_congr rfl fun l hl => ?_)
    obtain ⟨ha,hb'⟩ := mem_Icc.mp hl
    rcases hb'.lt_or_eq with lt|rfl
    · exact congrArg (f l) (((innerB l ha lt).2.2.mpr ⟨hc,zero⟩).trans hx.symm)
    · simp [f]
where
  outerHelper {N K h b : ℕ} (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ) (Y : Fin N → Fin K) :
    (∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
        Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
          Real.exp ((1 / (batchCountTotal Y b l : ℝ)) *
            ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y))) ≤ scLoss Z Y b ∧
    (scLoss Z Y b =
        ∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
          Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
            Real.exp ((1 / (batchCountTotal Y b l : ℝ)) *
              ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y)) ↔
      (∃ α : ℝ, ∀ n m : Fin N, Y n = Y m → inner ℝ (Z n) (Z m) = α) ∧
      (∃ β : ℝ, ∀ n m : Fin N, Y n ≠ Y m → inner ℝ (Z n) (Z m) = β)) := by
    classical
    clear * - hb hZ
    have innerBound (y : Fin K) (B : Sym (Fin N) b)
      (hB : 2 ≤ Multiset.card (batchClass Y (B : Multiset (Fin N)) y)) :
      ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
          Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
            (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
              Real.exp (sInd Z Y B y i)))).sum ≤ scClassBatchLoss Z Y (B : Multiset (Fin N)) y ∧
      (scClassBatchLoss Z Y (B : Multiset (Fin N)) y =
          ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
            Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
              (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
                Real.exp (sInd Z Y B y i)))).sum ↔
        ∀ i ∈ batchClass Y (B : Multiset (Fin N)) y,
          (∃ C : ℝ, ∀ j ∈ (batchClass Y (B : Multiset (Fin N)) y).erase i,
            inner ℝ (Z i) (Z j) = C) ∧
          (∃ D : ℝ, ∀ j ∈ batchClassCompl Y (B : Multiset (Fin N)) y, inner ℝ (Z i) (Z j) = D)) := by
      classical
      let S (T : Multiset (Fin N)) (f : Fin N → ℝ) := (T.map f).sum
      have affine (T : Multiset (Fin N)) (f : Fin N → ℝ) (a c : ℝ) :
          S T (fun j => a * f j + c) = a * S T f + T.card * c := by
        induction T using Multiset.induction_on with
        | empty => simp [S]
        | cons x t ih =>
          simp only [S, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one] at ih ⊢
          rw [ih]
          ring
      have compare (T : Multiset (Fin N)) (f g : Fin N → ℝ) (H : ∀ j ∈ T, f j ≤ g j) :
          S T f ≤ S T g ∧ (S T f = S T g ↔ ∀ j ∈ T, f j = g j) := by
        induction T using Multiset.induction_on with
        | empty => simp [S]
        | cons x t ih =>
          have hx := H x (by simp)
          obtain ⟨ht, he⟩ := ih (fun j hj => H j (by simp [hj]))
          simp only [S, Multiset.map_cons, Multiset.sum_cons] at *
          refine ⟨add_le_add hx ht, ?_⟩
          rw [Multiset.forall_mem_cons, ← he]
          constructor
          · intro e
            exact ⟨by linarith only [hx, ht, e], by linarith only [hx, ht, e]⟩
          · rintro ⟨a,b⟩
            rw [a,b]
      have jensen (T : Multiset (Fin N)) (f : Fin N → ℝ) :
          let u := S T f / T.card
          T.card * Real.exp u ≤ S T (fun j => Real.exp (f j)) ∧
            (T.card * Real.exp u = S T (fun j => Real.exp (f j)) ↔
              ∃ c, ∀ j ∈ T, f j = c) := by
        dsimp only
        by_cases ht : T = 0
        · simp [ht,S]
        have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast ((Multiset.card_pos.mpr ht).ne')
        let u := S T f / T.card
        let g := fun j => Real.exp u * f j + Real.exp u * (1-u)
        have tan (j) : g j ≤ Real.exp (f j) := by
          have e := Real.add_one_le_exp (f j-u)
          have p := mul_le_mul_of_nonneg_left e (Real.exp_pos u).le
          rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
          dsimp [g]
          linarith only [p]
        have eqtan (j) : g j = Real.exp (f j) ↔ f j = u := by
          constructor
          · intro e
            by_contra h
            have p := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr h)) (Real.exp_pos u)
            rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
            dsimp [g] at e
            linarith only [p,e]
          · intro e
            simp [g,e]
            ring
        have val : S T g = T.card * Real.exp u := by
          rw [show S T g = _ from affine T f _ _]
          have hu : u * T.card = S T f := div_mul_cancel₀ _ hn
          rw [← hu]
          ring
        change T.card * Real.exp u ≤ _ ∧ (T.card * Real.exp u = _ ↔ _)
        rw [← val]
        obtain ⟨hle,he⟩ := compare T g _ (fun j _ => tan j)
        refine ⟨hle, he.trans ?_⟩
        constructor
        · intro h
          exact ⟨u,fun j hj => (eqtan j).mp (h j hj)⟩
        · rintro ⟨c,hc⟩
          have hc' := (compare T f (fun _ => c) (fun j hj => (hc j hj).le)).2.mpr hc
          have hconst := affine T f 0 c
          simp only [zero_mul,zero_add] at hconst
          have hu : u = c := by
            dsimp [u]
            rw [hc',hconst]
            field_simp
          exact fun j hj => (eqtan j).mpr ((hc j hj).trans hu.symm)
      let P := batchClass Y (B : Multiset (Fin N)) y
      let Q := batchClassCompl Y (B : Multiset (Fin N)) y
      let p : ℝ := P.card - 1
      have hp : 0 < p := by
        have : (2:ℝ) ≤ P.card := by exact_mod_cast hB
        dsimp [p]
        linarith only [this]
      have splitB : (B : Multiset (Fin N)) = P + Q :=
        (Multiset.filter_add_not (fun j => Y j = y) _).symm
      let L := fun i => Real.log (p + Q.card * Real.exp (sInd Z Y B y i))
      let R := fun i => -(1/p * S (P.erase i) (fun j => scLogRatio Z B i j))
      have point (i) (hi : i ∈ P) :
          L i ≤ R i ∧ (L i = R i ↔
            (∃ c, ∀ j ∈ P.erase i, inner ℝ (Z i) (Z j) = c) ∧
            (∃ c, ∀ j ∈ Q, inner ℝ (Z i) (Z j) = c)) := by
        let f := fun j => inner ℝ (Z i) (Z j)
        let T := P.erase i
        have hc : (T.card : ℝ) = p := by
          dsimp [T,p]
          rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one, Nat.cast_sub (by change 2 ≤ P.card at hB; omega : 1 ≤ P.card)]
          norm_num
        let u := S T f / p
        let v := S Q f / Q.card
        have si : sInd Z Y B y i = v-u := by
          change -(1/p) * S T f + (if P.card = b then 0 else 1/(Q.card:ℝ) * S Q f) = v-u
          split_ifs with e
          · have eq := congrArg Multiset.card splitB
            rw [Multiset.card_add, Sym.card_coe] at eq
            have : Q.card = 0 := by omega
            simp [v,this,u,div_eq_mul_inv]
            ring
          · dsimp [u,v]
            ring
        let E := fun j => Real.exp (f j)
        let d := S T E + S Q E
        have h1 := jensen T f
        have h2 := jensen Q f
        dsimp only at h1 h2
        rw [hc] at h1
        change p * Real.exp u ≤ S T E ∧ (_ ↔ _) at h1
        change Q.card * Real.exp v ≤ S Q E ∧ (_ ↔ _) at h2
        have q0 : 0 ≤ (Q.card:ℝ) := by positivity
        have dpos : 0 < d := add_pos_of_pos_of_nonneg
          (lt_of_lt_of_le (mul_pos hp (Real.exp_pos u)) h1.1)
          (le_trans (mul_nonneg q0 (Real.exp_pos v).le) h2.1)
        have denom : S ((B : Multiset (Fin N)).erase i) E = d := by
          rw [splitB, Multiset.erase_add_left_pos _ hi]
          simp [S,d,T]
        have rr : R i = Real.log d - u := by
          have ratio (j) : scLogRatio Z B i j = 1 * f j + (-Real.log d) := by
            change Real.log (Real.exp (f j) / S ((B : Multiset (Fin N)).erase i) E) = _
            rw [denom,Real.log_div (Real.exp_pos _).ne' dpos.ne',Real.log_exp]
            ring
          dsimp only [R]
          change -(1/p * S T _) = _
          simp_rw [ratio]
          rw [affine,hc]
          dsimp [u]
          field_simp
          <;> ring
        let a := p * Real.exp u + Q.card * Real.exp v
        have apos : 0 < a := add_pos_of_pos_of_nonneg (mul_pos hp (Real.exp_pos _))
          (mul_nonneg q0 (Real.exp_pos _).le)
        have ll : L i = Real.log a - u := by
          dsimp only [L]
          rw [si,Real.exp_sub]
          rw [← Real.log_exp u, ← Real.log_div apos.ne' (Real.exp_pos u).ne']
          congr 1
          dsimp [a]
          simp only [Real.log_exp]
          field_simp <;> ring
        rw [ll,rr,sub_le_sub_iff_right,sub_left_inj,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr apos) (Set.mem_Ioi.mpr dpos)] <;> try assumption
        all_goals first
          | exact ⟨Real.log_le_log apos (add_le_add h1.1 h2.1),by
              rw [← h1.2, ← h2.2]
              dsimp [a,d]
              constructor
              · intro e
                exact ⟨by linarith only [e,h1.1,h2.1],by linarith only [e,h1.1,h2.1]⟩
              · rintro ⟨e1,e2⟩
                rw [e1,e2]⟩
          | assumption
      have total := compare P L R (fun i hi => (point i hi).1)
      have sumR : scClassBatchLoss Z Y B y = S P R := by
        unfold scClassBatchLoss
        rw [if_pos (by omega)]
        have H := affine P (fun i => 1/p * S (P.erase i) (fun j => scLogRatio Z B i j)) (-1) 0
        simpa [S,R,p,P] using H.symm
      rw [sumR]
      change S P L ≤ S P R ∧ (S P R = S P L ↔ _)
      refine ⟨total.1, eq_comm.trans (total.2.trans ?_)⟩
      exact forall_congr' (fun i => forall_congr' (fun hi => (point i hi).2))
    let S (T : Multiset (Fin N)) (f : Fin N → ℝ) := (T.map f).sum
    have affine (T : Multiset (Fin N)) (f : Fin N → ℝ) (a c : ℝ) :
        S T (fun j => a * f j + c) = a * S T f + T.card * c := by
      induction T using Multiset.induction_on with
      | empty => simp [S]
      | cons x t ih =>
        simp only [S, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one] at ih ⊢
        rw [ih]
        ring
    have compare (T : Multiset (Fin N)) (f g : Fin N → ℝ) (H : ∀ j ∈ T, f j ≤ g j) :
        S T f ≤ S T g ∧ (S T f = S T g ↔ ∀ j ∈ T, f j = g j) := by
      induction T using Multiset.induction_on with
      | empty => simp [S]
      | cons x t ih =>
        have hx := H x (by simp)
        obtain ⟨ht, he⟩ := ih (fun j hj => H j (by simp [hj]))
        simp only [S, Multiset.map_cons, Multiset.sum_cons] at *
        refine ⟨add_le_add hx ht, ?_⟩
        rw [Multiset.forall_mem_cons, ← he]
        constructor
        · intro e
          exact ⟨by linarith only [hx,ht,e], by linarith only [hx,ht,e]⟩
        · rintro ⟨a,b⟩
          rw [a,b]

    let P (y : Fin K) (B : Sym (Fin N) b) := batchClass Y (B : Multiset (Fin N)) y
    let Q (y : Fin K) (B : Sym (Fin N) b) := batchClassCompl Y (B : Multiset (Fin N)) y
    have cards y B : (P y B).card + (Q y B).card = b := by
      rw [← Multiset.card_add]
      change ((B : Multiset (Fin N)).filter _ + (B : Multiset (Fin N)).filter _).card = b
      rw [Multiset.filter_add_not, Sym.card_coe]
    have meanId y B (hp : 2 ≤ (P y B).card) :
        S (P y B) (sInd Z Y B y) = (P y B).card * sAux Z Y B y := by
      let T := P y B
      let U := Q y B
      let f := fun i => S (T.erase i) (fun j => inner ℝ (Z i) (Z j))
      let g := fun i => S U (fun j => inner ℝ (Z i) (Z j))
      have addS (V : Multiset (Fin N)) (u v : Fin N → ℝ) :
          S V (fun i => u i + v i) = S V u + S V v := by
        induction V using Multiset.induction_on with
        | empty => simp [S]
        | cons x t ih => simp only [S, Multiset.map_cons, Multiset.sum_cons] at *; linarith only [ih]
      have scale (V : Multiset (Fin N)) (u : Fin N → ℝ) (a : ℝ) :
          S V (fun i => a * u i) = a * S V u := by simpa using affine V u a 0
      have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (show T.card ≠ 0 by change 2 ≤ T.card at hp; omega)
      change S T (fun i => -(1/((T.card:ℝ)-1)) * f i +
        (if T.card = b then 0 else 1/(U.card:ℝ) * g i)) =
        T.card * (-(1/((T.card:ℝ)*(T.card-1))) * S T f +
          (if T.card = b then 0 else 1/((T.card:ℝ)*U.card) * S T g))
      by_cases hz : T.card = b
      · simp only [if_pos hz,add_zero,scale,mul_inv_rev,one_div]
        field_simp
        <;> ring
      · simp only [if_neg hz,addS,scale,one_div,mul_inv_rev]
        field_simp
        <;> ring
    let F (l : ℕ) (x : ℝ) := Real.log ((l:ℝ)-1+((b:ℝ)-l)*Real.exp x)
    let D (l : ℕ) (x : ℝ) := ((b:ℝ)-l)*Real.exp x / ((l:ℝ)-1+((b:ℝ)-l)*Real.exp x)
    have tangent l (hl : l ∈ Icc 2 b) (u x : ℝ) :
        D l u * (x-u) + F l u ≤ F l x ∧
        (D l u * (x-u) + F l u = F l x ↔ l = b ∨ x = u) := by
      by_cases he : l = b
      · simp [he,D,F]
      obtain ⟨hl₂,hlb⟩ := mem_Icc.mp hl
      let a := (l:ℝ)-1
      let c := (b:ℝ)-l
      have ha : 0 < a := by
        dsimp [a]
        have : (2:ℝ) ≤ l := by exact_mod_cast hl₂
        linarith only [this]
      have hc : 0 < c := sub_pos.mpr (by exact_mod_cast (lt_of_le_of_ne hlb he))
      have hpos (z : ℝ) : 0 < a+c*Real.exp z := by positivity
      have hd (z : ℝ) : HasDerivAt (F l) (D l z) z := by
        convert (((Real.hasDerivAt_exp z).const_mul c).const_add a).log (hpos z).ne' using 1 <;>
          simp [F,D,a,c,add_comm] <;> ring
      have mono : StrictMono (D l) := by
        intro v w hv
        change c*Real.exp v / _ < c*Real.exp w / _
        apply (div_lt_div_iff₀ (hpos v) (hpos w)).2
        linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hv) hc) ha]
      have mv (v w : ℝ) (h : v < w) := exists_hasDerivAt_eq_slope (F l) (D l) h
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      rcases lt_trichotomy x u with h|h|h
      · obtain ⟨z,hz,e⟩ := mv x u h
        have p := mul_lt_mul_of_pos_right (mono hz.2) (sub_pos.mpr h)
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at e
        have s : D l u * (x-u) + F l u < F l x := by linarith only [p,e]
        simp [s.le,s.ne,he,h.ne]
      · simp [h]
      · obtain ⟨z,hz,e⟩ := mv u x h
        have p := mul_lt_mul_of_pos_right (mono hz.1) (sub_pos.mpr h)
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at e
        have s : D l u * (x-u) + F l u < F l x := by linarith only [p,e]
        simp [s.le,s.ne,he,h.ne']
    let C (y : Fin K) (B : Sym (Fin N) b) := scClassBatchLoss Z Y (B : Multiset (Fin N)) y
    let G (l : ℕ) (f : Fin K → Sym (Fin N) b → ℝ) := ∑ y, ∑ B ∈ batchesWithCount Y b y l, f y B
    have regroup : scLoss Z Y b = ∑ l ∈ Icc 2 b, G l C := by
      have batch (B : Sym (Fin N) b) : scBatchLoss Z Y (B : Multiset (Fin N)) = ∑ y, C y B := by
        let r (y : Fin K) (i : Fin N) := if 1 < (P y B).card then
          1 / ((P y B).card - 1 : ℝ) * S ((P y B).erase i) (fun j => scLogRatio Z B i j) else 0
        have partition (V : Multiset (Fin N)) :
            S V (fun i => r (Y i) i) = ∑ y, S (batchClass Y V y) (r y) := by
          induction V using Multiset.induction_on with
          | empty => simp [S,batchClass]
          | cons i t ih =>
            have step y : S (batchClass Y (i ::ₘ t) y) (r y) =
                (if Y i = y then r y i else 0) + S (batchClass Y t y) (r y) := by
              by_cases h : Y i = y <;> simp [S,batchClass,h]
            simp only [step,Finset.sum_add_distrib]
            simpa [S] using congrArg (r (Y i) i + ·) ih
        change -S _ (fun i => r (Y i) i) = _
        rw [partition, ← Finset.sum_neg_distrib]
        apply sum_congr rfl
        intro y _
        by_cases h : 1 < (P y B).card
        · simp [C,r,scClassBatchLoss,P,S] at h ⊢
          simp [h]
        · change ¬ 1 < (batchClass Y (B : Multiset (Fin N)) y).card at h
          simp [C,r,scClassBatchLoss,P,S,h]
      simp only [scLoss,batch,G,batchesWithCount,Finset.sum_filter]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro B _
      by_cases h : 2 ≤ (P y B).card
      · have hm : (P y B).card ∈ Icc 2 b := mem_Icc.mpr ⟨h,by have := cards y B; omega⟩
        change C y B = ∑ x ∈ Icc 2 b, if (P y B).card = x then C y B else 0
        simp [hm]
      · have hz : C y B = 0 := if_neg (by change ¬ 1 < (P y B).card; omega)
        simp [hz]
    let M (l : ℕ) : ℝ := batchCountTotal Y b l
    let u (l : ℕ) := 1 / M l * G l (fun y B => sAux Z Y B y)
    let A (l : ℕ) (y : Fin K) (B : Sym (Fin N) b) :=
      (l:ℝ) * (D l (u l) * sAux Z Y B y + (F l (u l) - D l (u l) * u l))
    have linearG l (f : Fin K → Sym (Fin N) b → ℝ) (a c : ℝ) :
        G l (fun y B => a * f y B + c) = a * G l f + M l * c := by
      simp [G,M,batchCountTotal,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    have mass l : G l (A l) = (l:ℝ) * M l * F l (u l) := by
      let f := fun (y : Fin K) (B : Sym (Fin N) b) => sAux Z Y B y
      have e := linearG l f ((l:ℝ)*D l (u l)) ((l:ℝ)*(F l (u l)-D l (u l)*u l))
      have eqA : A l = fun y B => ((l:ℝ)*D l (u l))*f y B + (l:ℝ)*(F l (u l)-D l (u l)*u l) := by
        funext y B; dsimp [A,f]; ring
      rw [eqA,e]
      by_cases h : M l = 0
      · have hnat : batchCountTotal Y b l = 0 := by simpa [M] using h
        have empty (y : Fin K) : batchesWithCount Y b y l = ∅ :=
          Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hnat) y (mem_univ _))
        have zero : G l f = 0 := by simp [G,empty]
        rw [zero,h]; ring
      · dsimp only [u,f]; field_simp; ring
    let Local (y : Fin K) (B : Sym (Fin N) b) := ∀ i ∈ P y B,
      (∃ c : ℝ, ∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = c) ∧
      (∃ d : ℝ, ∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d)
    have point l (hl : l ∈ Icc 2 b) y B (hm : B ∈ batchesWithCount Y b y l) :
        A l y B ≤ C y B ∧ (A l y B = C y B ↔ Local y B ∧
          ∀ i ∈ P y B, l = b ∨ sInd Z Y B y i = u l) := by
      have hc : (P y B).card = l := (mem_filter.mp hm).2
      have hp : 2 ≤ (P y B).card := hc.symm ▸ (mem_Icc.mp hl).1
      have hq : ((Q y B).card : ℝ) = (b:ℝ)-l := by
        have h : l + (Q y B).card = b := hc ▸ cards y B
        exact sub_eq_of_eq_add' (by exact_mod_cast h.symm) |>.symm
      let f := sInd Z Y B y
      have J := innerBound y B hp
      change S (P y B) (fun i => Real.log (((P y B).card:ℝ)-1+(Q y B).card*Real.exp (f i))) ≤ C y B ∧ (_ ↔ Local y B) at J
      change _ ∧ (C y B = S (P y B) (fun i => Real.log (((P y B).card:ℝ)-1+(Q y B).card*Real.exp (f i))) ↔ _) at J
      rw [hc,hq] at J
      let k := D l (u l)
      let d := F l (u l) - k*u l
      have t (i) : k*f i+d ≤ F l (f i) ∧ (k*f i+d = F l (f i) ↔ l=b ∨ f i=u l) := by
        convert tangent l hl (u l) (f i) using 2 <;> dsimp [k,d] <;> ring
      have cmp := compare (P y B) (fun i => k*f i+d) (fun i => F l (f i)) (fun i _ => (t i).1)
      have aff := affine (P y B) f k d
      have e : S (P y B) (fun i => k*f i+d) = A l y B := by
        rw [aff,show S (P y B) f = _ from meanId y B hp,hc]
        dsimp [A,k,d]; ring
      rw [e] at cmp
      refine ⟨cmp.1.trans J.1, ?_⟩
      constructor
      · intro H
        have e₁ := le_antisymm cmp.1 (H ▸ J.1)
        have e₂ := le_antisymm J.1 (H ▸ cmp.1)
        exact ⟨J.2.mp e₂.symm,fun i hi => (t i).2.mp (cmp.2.mp e₁ i hi)⟩
      · rintro ⟨H,V⟩
        exact (cmp.2.mpr fun i hi => (t i).2.mpr (V i hi)).trans (J.2.mpr H).symm
    let crit := ∀ l ∈ Icc 2 b, ∀ y B, B ∈ batchesWithCount Y b y l →
      Local y B ∧ ∀ i ∈ P y B, l = b ∨ sInd Z Y B y i = u l
    have leB l (hl : l ∈ Icc 2 b) y := fun B hm => (point l hl y B hm).1
    have ley l (hl : l ∈ Icc 2 b) y := sum_le_sum (leB l hl y)
    have lel l (hl : l ∈ Icc 2 b) : G l (A l) ≤ G l C := sum_le_sum (fun y _ => ley l hl y)
    have characterization :
        (∑ l ∈ Icc 2 b, G l (A l)) = (∑ l ∈ Icc 2 b, G l C) ↔ crit := by
      rw [sum_eq_sum_iff_of_le lel]
      apply forall_congr' ; intro l
      apply forall_congr' ; intro hl
      unfold G
      rw [sum_eq_sum_iff_of_le (fun y _ => ley l hl y)]
      simp only [mem_univ,true_implies]
      apply forall_congr' ; intro y
      rw [sum_eq_sum_iff_of_le (leB l hl y)]
      exact forall_congr' fun B => forall_congr' fun hm => (point l hl y B hm).2
    have constS (V : Multiset (Fin N)) (f : Fin N → ℝ) (c : ℝ) (H : ∀ i ∈ V, f i = c) :
        S V f = V.card*c := by
      change (V.map f).sum = _
      rw [Multiset.map_congr rfl (g := fun _ => c) H]
      simp
    have valInd y B i (hi : i ∈ P y B) (hp : 2 ≤ (P y B).card) (hm : (P y B).card < b)
        (a d : ℝ) (ha : ∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = a)
        (hd : ∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d) : sInd Z Y B y i = d-a := by
      have ht : ((P y B).card:ℝ)-1 ≠ 0 := by
        have : (2:ℝ) ≤ (P y B).card := by exact_mod_cast hp
        linarith only [this]
      have hq : ((Q y B).card:ℝ) ≠ 0 := by
        have := cards y B
        exact_mod_cast (show (Q y B).card ≠ 0 by omega)
      have ec : (((P y B).erase i).card:ℝ) = (P y B).card-1 := by
        rw [Multiset.card_erase_of_mem hi,Nat.pred_eq_sub_one,Nat.cast_sub (by omega : 1 ≤ (P y B).card)]
        norm_num
      change -(1/((P y B).card-1:ℝ))* S ((P y B).erase i) _ +
        (if (P y B).card = b then 0 else (1/((Q y B).card:ℝ))* S (Q y B) _) = _
      rw [if_neg hm.ne,constS _ _ a ha,constS _ _ d hd,ec]
      field_simp
      <;> ring
    change (∑ l ∈ Icc 2 b, (l:ℝ)*M l*F l (u l)) ≤ _ ∧ (_ = (∑ l ∈ Icc 2 b, (l:ℝ)*M l*F l (u l)) ↔ _)
    simp_rw [← mass]
    rw [regroup]
    refine ⟨sum_le_sum lel,eq_comm.trans (characterization.trans ?_)⟩
    constructor
    · intro H
      have self (n : Fin N) : inner ℝ (Z n) (Z n) = ρ^2 := by rw [real_inner_self_eq_norm_sq,hZ]
      have same (n m : Fin N) (hnm : Y n = Y m) : inner ℝ (Z n) (Z m) = ρ^2 := by
        let R := Multiset.replicate (b-3) n
        let B : Sym (Fin N) b := ⟨n ::ₘ n ::ₘ m ::ₘ R,by simp [R]; omega⟩
        have p : P (Y n) B = n ::ₘ n ::ₘ m ::ₘ R := by
          change Multiset.filter _ (n ::ₘ n ::ₘ m ::ₘ R) = _
          simp [R,hnm,Multiset.mem_replicate]
        have hc : (P (Y n) B).card = b := by rw [p]; simp [R]; omega
        have hm : B ∈ batchesWithCount Y b (Y n) b := mem_filter.mpr ⟨mem_univ _,hc⟩
        obtain ⟨c,hc'⟩ := ((H b (mem_Icc.mpr ⟨by omega,le_rfl⟩) (Y n) B hm).1 n (by simp [p])).1
        rw [p,Multiset.erase_cons_head] at hc'
        exact (hc' m (by simp)).trans ((hc' n (by simp)).symm.trans (self n))
      refine ⟨⟨ρ^2,same⟩, ⟨u (b-1)+ρ^2,?_⟩⟩
      intro n m hnm
      let R := Multiset.replicate (b-2) n
      let B : Sym (Fin N) b := ⟨n ::ₘ m ::ₘ R,by simp [R]; omega⟩
      have p : P (Y n) B = n ::ₘ R := by
        change Multiset.filter _ (n ::ₘ m ::ₘ R) = _
        simp [R,hnm.symm,Multiset.mem_replicate]
      have q : Q (Y n) B = {m} := by
        change Multiset.filter _ (n ::ₘ m ::ₘ R) = _
        have er : R.filter (fun j => Y j ≠ Y n) = 0 := Multiset.filter_eq_nil.mpr (fun j hj => by rw [Multiset.eq_of_mem_replicate hj]; simp)
        simp [hnm.symm,er]
      have hc : (P (Y n) B).card = b-1 := by rw [p]; simp [R]; omega
      have hm : B ∈ batchesWithCount Y b (Y n) (b-1) := mem_filter.mpr ⟨mem_univ _,hc⟩
      have hi : n ∈ P (Y n) B := by simp [p]
      have e := (H (b-1) (mem_Icc.mpr ⟨by omega,by omega⟩) (Y n) B hm).2 n hi
      have v := valInd (Y n) B n hi (by omega) (by omega) (ρ^2) (inner ℝ (Z n) (Z m))
        (by intro j hj; rw [p,Multiset.erase_cons_head] at hj; have hh := (Multiset.mem_replicate.mp hj).2; subst j; exact self n)
        (by intro j hj; simpa [q] using congrArg (fun k => inner ℝ (Z n) (Z k)) (Multiset.mem_singleton.mp (q ▸ hj)))
      linarith only [e.resolve_left (by omega),v]
    · rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩
      have loc y B i (hi : i ∈ P y B) :
          (∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = a) ∧
          (∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d) := by
        have ei : Y i = y := (Multiset.mem_filter.mp hi).2
        exact ⟨fun j hj => ha _ _ (ei.trans (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hj)).2.symm),
          fun j hj => hd _ _ (by rw [ei]; exact Ne.symm (Multiset.mem_filter.mp hj).2)⟩
      intro l hl y B hm
      refine ⟨fun i hi => ⟨⟨a,(loc y B i hi).1⟩,⟨d,(loc y B i hi).2⟩⟩,?_⟩
      by_cases he : l = b
      · exact fun _ _ => Or.inl he
      have h₂ := (mem_Icc.mp hl).1
      have hlt := lt_of_le_of_ne (mem_Icc.mp hl).2 he
      have vi y' B' (hm' : B' ∈ batchesWithCount Y b y' l) i' (hi' : i' ∈ P y' B') :
          sInd Z Y B' y' i' = d-a := by
        have hc : (P y' B').card = l := (mem_filter.mp hm').2
        exact valInd y' B' i' hi' (by omega) (by omega) a d (loc _ _ _ hi').1 (loc _ _ _ hi').2
      have aux y' B' (hm' : B' ∈ batchesWithCount Y b y' l) : sAux Z Y B' y' = d-a := by
        have hc : (P y' B').card = l := (mem_filter.mp hm').2
        have eq := meanId y' B' (by omega)
        rw [constS _ _ _ (vi _ _ hm'),hc] at eq
        exact mul_left_cancel₀ (by exact_mod_cast (show l ≠ 0 by omega)) eq.symm
      have sum : G l (fun y' B' => sAux Z Y B' y') = M l * (d-a) := by
        calc
          _ = G l (fun _ _ => d-a) := sum_congr rfl fun y' _ => sum_congr rfl (aux y')
          _ = _ := by simpa using linearG l (fun _ _ => 0) 0 (d-a)
      have pos : 0 < M l := by
        change 0 < (↑(∑ y', (batchesWithCount Y b y' l).card) : ℝ)
        exact_mod_cast lt_of_lt_of_le (Finset.card_pos.mpr ⟨B,hm⟩)
          (Finset.single_le_sum (fun y' _ => Nat.zero_le (batchesWithCount Y b y' l).card) (mem_univ y))
      have eu : u l = d-a := by dsimp only [u]; rw [sum]; field_simp
      exact fun i hi => Or.inr ((vi y B hm i hi).trans eu.symm)
  innerHelper {N K h b : ℕ} (hK : 2 ≤ K) (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ)
    (Y : Fin N → Fin K) (hY : IsBalanced Y) (l : ℕ) (hl : 2 ≤ l) (hlb : l < b) : 0 < batchCountTotal Y b l ∧ (
    -((K : ℝ) / ((K : ℝ) - 1)) * ρ ^ 2 ≤
      (1 / (batchCountTotal Y b l : ℝ)) * ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y ∧
    ((1 / (batchCountTotal Y b l : ℝ)) * ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y =
        -((K : ℝ) / ((K : ℝ) - 1)) * ρ ^ 2 ↔
      (∀ n m : Fin N, Y n = Y m → Z n = Z m) ∧ ∑ n, Z n = 0)) := by
    classical
    clear * - hK hKh hb hN hρ hZ hY hl hlb
    let y₀ : Fin K := ⟨0, by omega⟩
    let F := fun y => batchesWithCount Y b y l
    have same (y z : Fin K) : labelCount Y y = labelCount Y z :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) ((hY y).trans (hY z).symm)
    have cards (y z : Fin K) : (F y).card = (F z).card := by
      let e : {i // Y i = y} ≃ {i // Y i = z} := Fintype.equivOfCardEq (by
        simpa [Fintype.card_subtype, labelCount] using same y z)
      let σ := e.extendSubtype
      have hs (i) : Y (σ i) = z ↔ Y i = y := by
        by_cases hi : Y i = y
        · exact iff_of_true (e.extendSubtype_mem i hi) hi
        · exact iff_of_false (e.extendSubtype_not_mem i hi) hi
      have transport (u v : Fin K) (p : Equiv.Perm (Fin N))
          (hp : ∀ i, Y (p i) = v ↔ Y i = u) (B : Sym (Fin N) b) (hB : B ∈ F u) :
          Sym.map p B ∈ F v := by
        have h := (mem_filter.mp hB).2
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        unfold batchClass at h ⊢
        simp only [Sym.coe_map, Multiset.filter_map, Function.comp_def]
        simpa only [hp, Multiset.card_map] using h
      apply Finset.card_nbij' (Sym.map σ) (Sym.map σ.symm)
      · intro B hB
        exact transport y z σ hs B hB
      · intro B hB
        exact transport z y σ.symm (fun i => by simpa using (hs (σ.symm i)).symm) B hB
      · intro B _
        simp [Sym.map_map]
      · intro B _
        simp [Sym.map_map]
    have cf_cls {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (σ : Equiv.Perm (Fin N))
        (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (B : Sym (Fin N) b) :
        batchClass Y ((Sym.map σ B : Sym (Fin N) b) : Multiset (Fin N)) y
          = (batchClass Y (B : Multiset (Fin N)) y).map σ := by
      simp only [batchClass, Sym.coe_map, Multiset.filter_map]
      congr 1
      apply Multiset.filter_congr
      intro x _; simp [hσ]

    have cf_clsc {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (σ : Equiv.Perm (Fin N))
        (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (B : Sym (Fin N) b) :
        batchClassCompl Y ((Sym.map σ B : Sym (Fin N) b) : Multiset (Fin N)) y
          = (batchClassCompl Y (B : Multiset (Fin N)) y).map σ := by
      simp only [batchClassCompl, Sym.coe_map, Multiset.filter_map]
      congr 1
      apply Multiset.filter_congr
      intro x _; simp [hσ]

    have cf_inv {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (l : ℕ) (σ : Equiv.Perm (Fin N))
        (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (n m : Fin N) :
        ∑ B ∈ batchesWithCount Y b y l,
          ((Multiset.count (σ n) (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
            (Multiset.count (σ m) (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) =
        ∑ B ∈ batchesWithCount Y b y l,
          ((Multiset.count n (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
            (Multiset.count m (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) := by
      have hσ' : ∀ x, (Y (σ.symm x) = y ↔ Y x = y) := fun x => by
        conv_rhs => rw [← σ.apply_symm_apply x]
        rw [hσ]
      symm
      apply Finset.sum_nbij' (fun B => Sym.map σ B) (fun B => Sym.map σ.symm B)
      · intro B hB
        simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hB ⊢
        rw [cf_cls Y y σ hσ, Multiset.card_map, hB]
      · intro B hB
        simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hB ⊢
        rw [cf_cls Y y σ.symm hσ', Multiset.card_map, hB]
      · intro B _
        simp [Sym.map_map]
      · intro B _
        simp [Sym.map_map]
      · intro B _
        rw [cf_cls Y y σ hσ, cf_clsc Y y σ hσ, Multiset.count_map_eq_count' _ _ σ.injective,
          Multiset.count_map_eq_count' _ _ σ.injective]


    have cf_sum {N K : ℕ} (Y : Fin N → Fin K) (y : Fin K) (M : Multiset (Fin N))
        (p : Fin N → Prop) [DecidablePred p] (hM : ∀ x ∈ M, p x) :
        ∑ x ∈ univ.filter p, (Multiset.count x M : ℝ) = (Multiset.card M : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      rw [Multiset.sum_count_eq_card]
      intro a ha; simp [hM a ha]




    have factor {N K b : ℕ} (hb : 3 ≤ b) (Y : Fin N → Fin K) (y : Fin K) (l : ℕ)
        (hl : 1 ≤ l) (hlb : l < b) (n m : Fin N) (hn : Y n = y) (hm : Y m ≠ y) :
        combFactor Y b y l n m =
          ((batchesWithCount Y b y l).card : ℝ) /
            ((labelCount Y y : ℝ) * ((N : ℝ) - (labelCount Y y : ℝ))) := by
      set S : Fin N → Fin N → ℝ := fun n m => ∑ B ∈ batchesWithCount Y b y l,
          ((Multiset.count n (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
            (Multiset.count m (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) with hS
      set P := univ.filter (fun x : Fin N => Y x = y) with hP
      set Q := univ.filter (fun x : Fin N => ¬ Y x = y) with hQ
      have hconst : ∀ n' ∈ P, ∀ m' ∈ Q, S n' m' = S n m := by
        intro n' hn' m' hm'
        simp only [hP, hQ, mem_filter, mem_univ, true_and] at hn' hm'
        have h2 : n' ≠ m' := by rintro rfl; exact hm' hn'
        have h3 : n ≠ m' := by rintro rfl; exact hm' hn
        let σ : Equiv.Perm (Fin N) := (Equiv.swap m m').trans (Equiv.swap n n')
        have hσ : ∀ x, (Y (σ x) = y ↔ Y x = y) := by
          intro x
          have e1 : ∀ z, (Y (Equiv.swap n n' z) = y ↔ Y z = y) := by
            intro z; rcases eq_or_ne z n with rfl | hz
            · simp [hn, hn']
            rcases eq_or_ne z n' with rfl | hz'
            · simp [hn, hn']
            · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
          have e2 : ∀ z, (Y (Equiv.swap m m' z) = y ↔ Y z = y) := by
            intro z; rcases eq_or_ne z m with rfl | hz
            · simp [hm, hm']
            rcases eq_or_ne z m' with rfl | hz'
            · simp [hm, hm']
            · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
          simp only [σ, Equiv.trans_apply, e1, e2]
        have hσn : σ n = n' := by
          simp only [σ, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hm hn) h3, Equiv.swap_apply_left]
        have hσm : σ m = m' := by
          simp only [σ, Equiv.trans_apply]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) (Ne.symm h2)]
        rw [← hσn, ← hσm]
        exact cf_inv Y y l σ hσ n m
      have hn0 : n ∈ P := by simp [hP, hn]
      have hm0 : m ∈ Q := by simp [hQ, hm]
      have htot : ∑ n' ∈ P, ∑ m' ∈ Q, S n' m' = ((batchesWithCount Y b y l).card : ℝ) * (l * (b - l)) := by
        have hB : ∀ B ∈ batchesWithCount Y b y l,
            (∑ n' ∈ P, (Multiset.count n' (batchClass Y (B : Multiset (Fin N)) y) : ℝ)) *
            (∑ m' ∈ Q, (Multiset.count m' (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) =
              (l : ℝ) * (b - l) := by
          intro B hBm
          simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hBm
          rw [hP, hQ, cf_sum Y y (batchClass Y (B : Multiset (Fin N)) y) (fun x => Y x = y)
              (by intro x hx; simp only [batchClass, Multiset.mem_filter] at hx; exact hx.2),
            cf_sum Y y (batchClassCompl Y (B : Multiset (Fin N)) y) (fun x => ¬ Y x = y)
              (by intro x hx; simp only [batchClassCompl, Multiset.mem_filter] at hx; exact hx.2), hBm]
          have := Multiset.filter_add_not (fun j => Y j = y) (B : Multiset (Fin N))
          have hc := congrArg Multiset.card this
          rw [Multiset.card_add, Sym.card_coe] at hc
          have : Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) = b - l := by
            rw [batchClassCompl]; simp only [ne_eq]; rw [batchClass] at hBm; omega
          rw [this, Nat.cast_sub hlb.le]
        simp only [hS]
        rw [sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        rw [sum_congr rfl (fun B hBm => (Finset.sum_mul_sum _ _ _ _).symm.trans (hB B hBm))]
        simp [sum_const, nsmul_eq_mul]
      have htot2 : ∑ n' ∈ P, ∑ m' ∈ Q, S n' m' = (P.card : ℝ) * Q.card * S n m := by
        rw [Finset.sum_congr rfl (fun n' hn' => Finset.sum_congr rfl (fun m' hm' => hconst n' hn' m' hm'))]
        simp [sum_const, nsmul_eq_mul]; ring
      have hPc : (P.card : ℝ) = labelCount Y y := rfl
      have hQc : (Q.card : ℝ) = N - labelCount Y y := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun x : Fin N => Y x = y)
        simp only [card_univ, Fintype.card_fin] at this
        have h' : ((labelCount Y y + Q.card : ℕ) : ℝ) = N := by exact_mod_cast this
        push_cast at h'; linarith only [h']
      have hPpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr ⟨n, hn0⟩
      have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr ⟨m, hm0⟩
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
      have hbl : (0 : ℝ) < (b : ℝ) - l := by
        have : (l : ℝ) < b := by exact_mod_cast hlb
        linarith only [this]
      rw [combFactor, ← hQc, ← hPc]
      change 1 / ((l : ℝ) * ((b : ℝ) - l)) * S n m = _
      have := htot.symm.trans htot2
      field_simp
      linarith only [this]
    have index_bound {N K h : ℕ} (hKh : K ≤ h + 1)
        (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ) (Y : Fin N → Fin K) :
        -(ρ ^ 2) * ∑ y, (labelCount Y y : ℝ) ^ 2 ≤
          ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
            inner ℝ (Z n) (Z m) ∧
        (∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
            inner ℝ (Z n) (Z m) = -(ρ ^ 2) * ∑ y, (labelCount Y y : ℝ) ^ 2 ↔
          (∑ n, Z n = 0) ∧ ∀ n m : Fin N, Y n = Y m → Z n = Z m) := by
      set S := ∑ n, Z n with hS
      let D : Fin K → ℝ := fun y => ∑ n ∈ univ.filter (fun n => Y n = y),
        ∑ m ∈ univ.filter (fun m => Y m = y), (ρ ^ 2 - inner ℝ (Z n) (Z m))
      have hin : ∀ n m, inner ℝ (Z n) (Z m) ≤ ρ ^ 2 := fun n m => by
        have := real_inner_le_norm (Z n) (Z m)
        rw [hZ, hZ] at this; linarith only [this]
      have hD0 : ∀ y, 0 ≤ D y := fun y =>
        sum_nonneg fun n _ => sum_nonneg fun m _ => sub_nonneg.2 (hin n m)
      have h1 : ∀ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
          inner ℝ (Z n) (Z m) = ∑ n ∈ univ.filter (fun n => Y n = y), inner ℝ (Z n) S
            - ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m = y),
              inner ℝ (Z n) (Z m) := by
        intro y; rw [← sum_sub_distrib]; refine sum_congr rfl fun n _ => ?_
        rw [hS, inner_sum]
        have := sum_filter_add_sum_filter_not univ (fun m => Y m = y) (fun m => inner ℝ (Z n) (Z m))
        simp only [ne_eq]; linarith only [this]
      have h2 : ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), inner ℝ (Z n) S = ‖S‖ ^ 2 := by
        rw [sum_fiberwise univ Y (fun n => inner ℝ (Z n) S), ← sum_inner, ← hS,
          real_inner_self_eq_norm_sq]
      have h3 : ∀ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m = y),
          inner ℝ (Z n) (Z m) = (labelCount Y y : ℝ) ^ 2 * ρ ^ 2 - D y := by
        intro y
        simp only [D, sum_sub_distrib, sum_const, labelCount, nsmul_eq_mul]
        ring
      have hT : ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
          inner ℝ (Z n) (Z m) = ‖S‖ ^ 2 - ρ ^ 2 * ∑ y, (labelCount Y y : ℝ) ^ 2 + ∑ y, D y := by
        simp only [h1, h3, sum_sub_distrib, h2, mul_sum]
        rw [show ∑ x, (labelCount Y x : ℝ) ^ 2 * ρ ^ 2 = ∑ x, ρ ^ 2 * (labelCount Y x : ℝ) ^ 2 from
          sum_congr rfl fun _ _ => mul_comm _ _]
        ring
      rw [hT]
      have hDs := sum_nonneg fun y (_ : y ∈ univ) => hD0 y
      refine ⟨by linarith only [hDs,sq_nonneg ‖S‖], ⟨fun heq => ?_, fun ⟨hS0, hc⟩ => ?_⟩⟩
      · have hsum : ‖S‖ ^ 2 + ∑ y, D y = 0 := by linarith only [heq]
        have hS2 : ‖S‖ ^ 2 = 0 := by linarith only [hDs,hsum,sq_nonneg ‖S‖]
        have hDz : ∑ y, D y = 0 := by linarith only [hsum,hS2]
        refine ⟨by simpa using hS2, fun n m hnm => ?_⟩
        have hy := (sum_eq_zero_iff_of_nonneg fun y _ => hD0 y).1 hDz (Y n) (mem_univ _)
        have hn : n ∈ univ.filter (fun k => Y k = Y n) := by simp
        have hm : m ∈ univ.filter (fun k => Y k = Y n) := by simp [hnm]
        have hy2 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ =>
          sub_nonneg.2 (hin k j)).1 hy n hn
        have hy3 := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hin n j)).1 hy2 m hm
        have hsq : ‖Z n - Z m‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hZ, hZ]; linarith only [hy3]
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
        exact sub_eq_zero.1 (norm_eq_zero.1 this)
      · have hDz : ∀ y, D y = 0 := fun y => by
          refine sum_eq_zero fun n hn => sum_eq_zero fun m hm => ?_
          simp only [mem_filter, mem_univ, true_and] at hn hm
          rw [← hc n m (hn.trans hm.symm), real_inner_self_eq_norm_sq, hZ]; ring
        simp only [hDz, sum_const_zero, hS0, norm_zero]
        ring
    let m := labelCount Y y₀
    let c := (F y₀).card
    have mpos : 0 < m := by
      have := hY y₀
      change K * m = N at this
      by_contra! hm
      simp [Nat.eq_zero_of_le_zero hm] at this
      omega
    have surj (y : Fin K) : ∃ i, Y i = y := by
      have hy : 0 < labelCount Y y := (same y y₀).symm ▸ mpos
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hy
      exact ⟨i,(mem_filter.mp hi).2⟩
    have cpos : 0 < c := by
      let z : Fin K := ⟨1, by omega⟩
      have hz : z ≠ y₀ := by intro e; have := congrArg Fin.val e; contradiction
      obtain ⟨i,hi⟩ := surj y₀
      obtain ⟨j,hj⟩ := surj z
      let A := Multiset.replicate l i
      let D := Multiset.replicate (b-l) j
      let B : Sym (Fin N) b := ⟨A+D,by simp [A,D]; omega⟩
      apply Finset.card_pos.mpr
      refine ⟨B,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change ((A+D).filter (fun i => Y i = y₀)).card = l
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx => (Multiset.eq_of_mem_replicate hx) ▸ hi),
        Multiset.filter_eq_nil.mpr (fun x hx => (Multiset.eq_of_mem_replicate hx) ▸ (hj ▸ hz))]
      simp [A]
    have total : batchCountTotal Y b l = K*c := by
      unfold batchCountTotal
      change ∑ y, (F y).card = _
      simp only [fun y => cards y y₀, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,c]
    let P (y : Fin K) := univ.filter (fun i => Y i = y)
    let Q (y : Fin K) := univ.filter (fun i => Y i ≠ y)
    let I (y : Fin K) := ∑ i ∈ P y, ∑ j ∈ Q y, inner ℝ (Z i) (Z j)
    let w : ℝ := c / ((m:ℝ)*(N-m))
    have expand (T : Multiset (Fin N)) (U : Finset (Fin N)) (f : Fin N → ℝ)
        (hs : ∀ x ∈ T, x ∈ U) :
        (T.map f).sum = ∑ x ∈ U, (T.count x : ℝ) * f x := by
      rw [Finset.sum_multiset_map_count]
      simp only [nsmul_eq_mul]
      apply Finset.sum_subset_zero_on_sdiff
      · intro x hx
        exact hs x (Multiset.mem_toFinset.mp hx)
      · intro x hx
        have hn : x ∉ T := fun h => (mem_sdiff.mp hx).2 (Multiset.mem_toFinset.mpr h)
        simp [Multiset.count_eq_zero.mpr hn]
      · intros
        rfl
    have rep (y : Fin K) : ∑ B ∈ F y, sRep Z Y B y = w * I y := by
      let A (B : Sym (Fin N) b) := batchClass Y (B : Multiset (Fin N)) y
      let D (B : Sym (Fin N) b) := batchClassCompl Y (B : Multiset (Fin N)) y
      let k : ℝ := 1 / ((l:ℝ)*(b-l))
      let g (B : Sym (Fin N) b) (i j : Fin N) := ((A B).count i : ℝ) * ((D B).count j : ℝ)
      have point B (hB : B ∈ F y) : sRep Z Y B y =
          ∑ i ∈ P y, ∑ j ∈ Q y, k * g B i j * inner ℝ (Z i) (Z j) := by
        have ha : (A B).card = l := (mem_filter.mp hB).2
        have hd := congrArg Multiset.card (Multiset.filter_add_not (fun i => Y i = y) (B : Multiset (Fin N)))
        rw [Multiset.card_add, Sym.card_coe] at hd
        change (A B).card + (D B).card = b at hd
        have hdc : (D B).card = b-l := by omega
        unfold sRep
        change (if (A B).card = b then _ else _) = _
        rw [if_neg (ha ▸ hlb.ne)]
        change 1 / ((A B).card * ((D B).card : ℝ)) * _ = _
        rw [ha,hdc,Nat.cast_sub hlb.le]
        rw [expand (A B) (P y) _ (fun i hi => mem_filter.mpr ⟨mem_univ _,(Multiset.mem_filter.mp hi).2⟩), Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [expand (D B) (Q y) _ (fun j hj => mem_filter.mpr ⟨mem_univ _,(Multiset.mem_filter.mp hj).2⟩)]
        simp only [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [k,g]
        ring
      rw [sum_congr rfl point, Finset.sum_comm]
      unfold I
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [Finset.sum_comm, Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      change combFactor Y b y l i j = _
      rw [factor hb Y y l (by omega) hlb i j (mem_filter.mp hi).2 (mem_filter.mp hj).2,
        same y y₀]
      change ((F y).card : ℝ) / _ = _
      rw [cards y y₀]
    let Collapse := ∀ n m : Fin N, Y n = Y m → Z n = Z m
    have boundSum (T : Multiset (Fin N)) (f : Fin N → ℝ) (a : ℝ) (hf : ∀ i ∈ T, f i ≤ a) :
        (T.map f).sum ≤ T.card * a := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        have hx := hf x (by simp)
        have ht := ih (fun j hj => hf j (by simp [hj]))
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith only [hx,ht]
    have constSum (T : Multiset (Fin N)) (f : Fin N → ℝ) (a : ℝ) (hf : ∀ i ∈ T, f i = a) :
        (T.map f).sum = T.card * a := by
      rw [Multiset.map_congr rfl (g := fun _ => a) hf]
      simp
    have att (y : Fin K) (B : Sym (Fin N) b) (hB : B ∈ F y) :
        -(ρ^2) ≤ sAtt Z Y B y ∧ (Collapse → sAtt Z Y B y = -(ρ^2)) := by
      let T := batchClass Y (B : Multiset (Fin N)) y
      have ht : T.card = l := (mem_filter.mp hB).2
      have htr : (2:ℝ) ≤ T.card := by exact_mod_cast (ht ▸ hl : 2 ≤ T.card)
      let a := fun i => ((T.erase i).map (fun j => inner ℝ (Z i) (Z j))).sum
      have cardE i (hi : i ∈ T) : ((T.erase i).card : ℝ) = T.card - 1 := by
        rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one, Nat.cast_sub (by omega : 1 ≤ T.card)]
        norm_num
      have pos : 0 < (T.card : ℝ) * (T.card-1) := mul_pos (by linarith only [htr]) (by linarith only [htr])
      change -(ρ^2) ≤ -(1 / ((T.card : ℝ)*(T.card-1))) * (T.map a).sum ∧ (Collapse → -(1 / ((T.card : ℝ)*(T.card-1))) * (T.map a).sum = _)
      constructor
      · have hbnd := boundSum T a ((T.card-1 : ℝ)*ρ^2) (fun i hi => by
          dsimp [a]
          rw [← cardE i hi]
          apply boundSum
          intro j _
          simpa [hZ,pow_two] using real_inner_le_norm (Z i) (Z j))
        rw [neg_mul, neg_le_neg_iff,one_div,← div_eq_inv_mul, div_le_iff₀ pos]
        linarith only [hbnd]
      · intro hc
        have hv := constSum T a ((T.card-1 : ℝ)*ρ^2) (fun i hi => by
          dsimp [a]
          rw [← cardE i hi]
          apply constSum
          intro j hj
          have he := hc i j ((Multiset.mem_filter.mp hi).2.trans
            (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hj)).2.symm)
          rw [he, real_inner_self_eq_norm_sq,hZ])
        rw [neg_mul, neg_inj,one_div,← div_eq_inv_mul, div_eq_iff pos.ne',hv]
        ring
    let A := ∑ y, ∑ B ∈ F y, sAtt Z Y B y
    let T : ℝ := batchCountTotal Y b l
    have tval : T = (K:ℝ)*c := by dsimp [T]; exact_mod_cast total
    have kval : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    have mval : (N:ℝ) = K*(m:ℝ) := by exact_mod_cast (hY y₀).symm
    have mp : (0:ℝ) < m := by exact_mod_cast mpos
    have cp : (0:ℝ) < c := by exact_mod_cast cpos
    have tp : 0 < T := tval ▸ mul_pos (by linarith only [kval]) cp
    have diff : (0:ℝ) < N-m := by rw [mval]; linarith only [mul_pos (sub_pos.mpr kval) mp]
    have wp : 0 < w := div_pos cp (mul_pos mp diff)
    have sumconst (a : ℝ) : ∑ y, ∑ _B ∈ F y, a = T*a := by
      simp [fun y => cards y y₀,tval,c,nsmul_eq_mul,mul_assoc]
    have ab : T * -(ρ^2) ≤ A := by
      rw [← sumconst]
      exact sum_le_sum fun y _ => sum_le_sum fun B hB => (att y B hB).1
    have ae (hc : Collapse) : A = T * -(ρ^2) := by
      rw [← sumconst]
      exact sum_congr rfl fun y _ => sum_congr rfl fun B hB => (att y B hB).2 hc
    have idx := index_bound hKh ρ hρ Z hZ Y
    change _ ≤ ∑ y, I y ∧ ((∑ y, I y) = _ ↔ _) at idx
    let L : ℝ := -(ρ^2) * (K*m^2 : ℝ)
    have lbs : -(ρ^2) * ∑ y, (labelCount Y y : ℝ)^2 = L := by
      simp [fun y => same y y₀,L,m,nsmul_eq_mul]
    rw [lbs] at idx
    have split : (∑ y, ∑ B ∈ F y, sAux Z Y B y) = A + w * ∑ y, I y := by
      simp only [sAux, sum_add_distrib,rep,Finset.mul_sum,A]
    let target : ℝ := -(K/(K-1 : ℝ))*ρ^2
    have base : T * -(ρ^2) + w * L = T * target := by
      have kd : (K:ℝ)-1 ≠ 0 := (sub_pos.mpr kval).ne'
      dsimp [w,L,target]
      rw [tval,mval]
      have dn : (K:ℝ)*m-m ≠ 0 := mval ▸ diff.ne'
      field_simp [kd,dn,mp.ne']
      <;> ring
    refine ⟨total ▸ Nat.mul_pos (by omega) cpos, ?_⟩
    change target ≤ 1 / T * (∑ y, ∑ B ∈ F y, sAux Z Y B y) ∧
      (1 / T * (∑ y, ∑ B ∈ F y, sAux Z Y B y) = target ↔ Collapse ∧ _)
    rw [split,one_div,← div_eq_inv_mul]
    constructor
    · apply (le_div_iff₀ tp).mpr
      rw [mul_comm,← base]
      exact add_le_add ab (mul_le_mul_of_nonneg_left idx.1 wp.le)
    · rw [div_eq_iff tp.ne',mul_comm target,← base]
      constructor
      · intro he
        have eq : (∑ y, I y) = L := by
          by_contra hn
          have := mul_lt_mul_of_pos_left (lt_of_le_of_ne idx.1 (Ne.symm hn)) wp
          linarith only [this,ab,he]
        exact (idx.2.mp eq).symm
      · rintro ⟨hc,hzero⟩
        rw [ae hc,idx.2.mpr ⟨hzero,hc⟩]
  simplexHelper {K h : ℕ} (hK : 2 ≤ K) (hKh : K ≤ h+1) (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ v : Fin K → Rep h, IsSphereInscribedRegularSimplex v ρ := by
    classical
    have k : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    have kn : (K:ℝ) ≠ 0 := by linarith
    let e (i : Fin K) : Rep K := EuclideanSpace.single i 1
    let w := ∑ i, e i
    have ee (i j) : inner ℝ (e i) (e j) = if i=j then 1 else 0 :=
      orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j
    have ew (i) : inner ℝ (e i) w = 1 := by simp [w,inner_sum,ee]
    have we (i) : inner ℝ w (e i) = 1 := by rw [real_inner_comm,ew]
    have ww : inner ℝ w w = K := by
      calc
        _ = ∑ i, inner ℝ (e i) w := sum_inner _ _ _
        _ = _ := by simp [ew]
    let S := LinearMap.ker (innerₛₗ ℝ w)
    have proper : S ≠ ⊤ := by
      intro ht
      have hw : w ∈ S := ht ▸ Submodule.mem_top
      change inner ℝ w w = 0 at hw
      exact kn (ww.symm.trans hw)
    have dim : Module.finrank ℝ S ≤ h := by
      have lt := Submodule.finrank_lt proper
      rw [finrank_euclideanSpace_fin] at lt
      omega
    let a := (stdOrthonormalBasis ℝ S).repr
    let E (i : Fin (Module.finrank ℝ S)) : Rep h := EuclideanSpace.single (Fin.castLE dim i) 1
    have EE (i j) : inner ℝ (E i) (E j) = if i=j then 1 else 0 := by
      simpa [E,Fin.ext_iff] using
        (orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin h)) (Fin.castLE dim i) (Fin.castLE dim j))
    let embed (z : S) := ∑ i, (a z i) • E i
    have iso (z t : S) : inner ℝ (embed z) (embed t) = inner ℝ (z : Rep K) (t : Rep K) := by
      change _ = inner ℝ z t
      have orth : Orthonormal ℝ E := orthonormal_iff_ite.mpr EE
      rw [← a.inner_map_map z t,PiLp.inner_apply]
      change inner ℝ (∑ i, a z i • E i) (∑ j, a t j • E j) = _
      rw [sum_inner]
      apply sum_congr rfl
      intro i _
      rw [real_inner_smul_left,orth.inner_right_fintype,Real.inner_apply,mul_comm]
    let v (i : Fin K) : S := ⟨e i - (1/(K:ℝ)) • w, by
      change inner ℝ w _ = 0
      rw [inner_sub_right,we,real_inner_smul_right,ww]
      field_simp <;> ring⟩
    have gram (i j) : inner ℝ (embed (v i)) (embed (v j)) = (if i=j then 1 else 0) - 1/(K:ℝ) := by
      rw [iso]
      change inner ℝ (e i - _ • w) (e j - _ • w) = _
      rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_smul_left,real_inner_smul_right,ee,we,ew,ww]
      field_simp
      <;> ring
    have zero : ∑ i, embed (v i) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [sum_inner]
      apply sum_eq_zero
      intro i _
      rw [inner_sum]
      simp only [gram,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp <;> exact sub_self _
    let s := Real.sqrt (1-1/(K:ℝ))
    have pos : 0 < 1-1/(K:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr k)
    have ns (i) : ‖embed (v i)‖ = s := by
      have t := gram i i
      rw [real_inner_self_eq_norm_sq,if_pos rfl] at t
      exact (Real.sqrt_sq (norm_nonneg (embed (v i)))).symm.trans (congrArg Real.sqrt t)
    refine ⟨fun i => (ρ/s) • embed (v i), ?_, ?_, ?_⟩
    · rw [← smul_sum,zero,smul_zero]
    · intro i
      have hs : 0 < s := Real.sqrt_pos.mpr pos
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hρ hs),ns,div_mul_cancel₀ _ hs.ne']
    · refine ⟨(ρ/s) * ((ρ/s) * (0-1/(K:ℝ))),fun i j hij => ?_⟩
      rw [real_inner_smul_left,real_inner_smul_right,gram,if_neg hij.ne]

end SupConGeometry
