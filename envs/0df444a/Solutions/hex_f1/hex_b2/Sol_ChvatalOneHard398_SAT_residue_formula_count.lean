-- Prove2me | solution 1 for ChvatalOneHard398.SAT.residue_formula_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:05.239975+00:00
-- url     : https://prove2.me/submissions/bba8f962-2b3b-4e5e-ac8d-ef5a009d7524

import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def arithGate (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d l : ℕ) : Gate :=
  ⟨[r.getD l zeroID, u, if l = 0 then zeroID else d + 10 * (l - 1) + 1], 2,
    truthTable 3 (digitFunction s (theta.testBit l))⟩
theorem dim_append (X : Functional) (gs : List Gate) :
    ({X with gates := X.gates ++ gs} : Functional).dim = X.dim + (gs.map Gate.size).sum := by
  simp [Functional.dim, List.map_append, List.sum_append]; omega
theorem arithGate_size (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d l : ℕ) :
    (arithGate s theta r u zeroID d l).size = 10 := by
  simp [arithGate, Gate.size]
theorem sum_arith_sizes (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d n : ℕ) :
    (((List.range n).map (arithGate s theta r u zeroID d)).map Gate.size).sum = 10 * n := by
  simp [List.map_map, Function.comp_def, arithGate_size, mul_comm]
theorem arith_fold (X : Functional) (r : List ℕ) (u theta zeroID : ℕ) (s : Bool) (n : ℕ) :
    List.foldl
      (fun b a =>
        ((pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).1,
          (pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).2[1]!,
          b.2.2 ++ [(pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).2[0]!]))
      (X, zeroID, []) (List.range n) =
    ({X with gates := X.gates ++ (List.range n).map (arithGate s theta r u zeroID X.dim)},
      (if n = 0 then zeroID else X.dim + 10 * (n - 1) + 1),
      (List.range n).map (fun l => X.dim + 10 * l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, pushGate]
    have hd := dim_append X ((List.range n).map (arithGate s theta r u zeroID X.dim))
    rw [sum_arith_sizes] at hd
    simp only [hd, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [arithGate]
      congr 3
    · simp
    · simp
theorem arithmetic_eq (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (s f : Bool) :
    arithmetic X L r u theta zeroID s f =
      (let Y : Functional := {X with gates := X.gates ++ (List.range L).map (arithGate s theta r u zeroID X.dim)}
       let c := if L = 0 then zeroID else X.dim + 10 * (L - 1) + 1
       ((if f then fixOutput Y c false else Y), (List.range L).map (fun l => X.dim + 10 * l), c)) := by
  unfold arithmetic
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, arith_fold, pure_bind]
  cases f <;> rfl
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def negTable : List (List Bool) := truthTable 1 (fun v => [!(v.getD 0 false)])
def tbody (weights : List ℕ) (K : ℕ) (b : Functional × List ℕ × IntLinear) (i : ℕ) :
    Functional × List ℕ × IntLinear :=
  let k := weights.length
  let L := residueBits K
  let a := weights[i]!
  let add := arithmetic b.1 L b.2.1 i (a % K) k false true
  let cmp := arithmetic add.1 L add.2.1 (k + 2) K k true false
  let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)])
  let sub := arithmetic q.1 L add.2.1 q.2[0]! K k true true
  (sub.1, sub.2.1, b.2.2 ++ [(i, ((a / K : ℕ) : ℤ)), (q.2[0]!, 1)])
def tX1 (k : ℕ) : Functional :=
  ⟨k, [], [⟨[], 1, truthTable 0 (fun _ => [false])⟩, ⟨[], 1, truthTable 0 (fun _ => [true])⟩], []⟩
theorem residueTemplate_eq_fold (weights : List ℕ) (K : ℕ) :
    residueTemplate weights K =
      (let r := (List.range weights.length).foldl (tbody weights K)
          (tX1 weights.length, List.replicate (residueBits K) weights.length, [])
       ⟨r.1, r.2.1, r.2.2⟩) := by
  unfold residueTemplate tbody
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def tGates (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) : List Gate :=
  let k := weights.length
  let R1 := (List.range L).map (fun l => d + 10 * l)
  let cC := if L = 0 then k else d + 10 * L + 10 * (L - 1) + 1
  (List.range L).map (arithGate false (weights[i]! % K) rho i k d) ++
  (List.range L).map (arithGate true K R1 (k + 2) k (d + 10 * L)) ++
  [⟨[cC], 1, negTable⟩] ++
  (List.range L).map (arithGate true K R1 (d + 20 * L) k (d + 20 * L + 3))
def tFix (k L d : ℕ) : List (ℕ × Bool) :=
  [((if L = 0 then k else d + 10 * (L - 1) + 1), false),
   ((if L = 0 then k else d + 20 * L + 3 + 10 * (L - 1) + 1), false)]
def tQuot (weights : List ℕ) (K L i d : ℕ) : IntLinear :=
  [(i, ((weights[i]! / K : ℕ) : ℤ)), (d + 20 * L, 1)]
theorem dim_ext (X : Functional) (g : List Gate) (z : List (ℕ × Bool)) :
    (⟨X.free, X.choices, X.gates ++ g, z⟩ : Functional).dim = X.dim + (g.map Gate.size).sum := by
  simp [Functional.dim, List.map_append, List.sum_append]; omega
theorem dim_fixOutput (X : Functional) (u : ℕ) (b : Bool) : (fixOutput X u b).dim = X.dim := rfl
theorem tbody_eq (weights : List ℕ) (K : ℕ) (X : Functional) (rho : List ℕ) (quot : IntLinear) (i : ℕ) :
    tbody weights K (X, rho, quot) i =
      (⟨X.free, X.choices, X.gates ++ tGates weights K (residueBits K) i rho X.dim,
          X.fixings ++ tFix weights.length (residueBits K) X.dim⟩,
        (List.range (residueBits K)).map (fun l => X.dim + 20 * residueBits K + 3 + 10 * l),
        quot ++ tQuot weights K (residueBits K) i X.dim) := by
  simp only [tbody, arithmetic_eq, pushGate, fixOutput, if_true, Bool.false_eq_true, if_false]
  simp only [List.append_assoc, dim_ext, List.map_append, List.sum_append, sum_arith_sizes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Gate.size, tGates, tFix, tQuot, negTable, List.getElem!_cons_zero, List.range_one]
  generalize X.dim = d
  have e1 : d + (10 * residueBits K + 10 * residueBits K) = d + 20 * residueBits K := by ring
  have e2 : d + (10 * residueBits K + (10 * residueBits K + (1 + 2 ^ 1))) =
      d + 20 * residueBits K + 3 := by ring
  simp only [e1, zero_add, add_zero]
  simp only [e2, List.singleton_append]
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def tD (k L i : ℕ) : ℕ := k + 4 + i * (30 * L + 3)
def tRho (k L i : ℕ) : List ℕ :=
  if i = 0 then List.replicate L k else (List.range L).map (fun l => tD k L (i - 1) + 20 * L + 3 + 10 * l)
def tAllGates (weights : List ℕ) (K L n : ℕ) : List Gate :=
  (List.range n).flatMap (fun i => tGates weights K L i (tRho weights.length L i) (tD weights.length L i))
def tAllFix (k L n : ℕ) : List (ℕ × Bool) := (List.range n).flatMap (fun i => tFix k L (tD k L i))
def tAllQuot (weights : List ℕ) (K L n : ℕ) : IntLinear :=
  (List.range n).flatMap (fun i => tQuot weights K L i (tD weights.length L i))
theorem tGates_size (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) :
    ((tGates weights K L i rho d).map Gate.size).sum = 30 * L + 3 := by
  simp only [tGates, List.map_append, List.sum_append, sum_arith_sizes, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.size, List.length_cons, List.length_nil]
  ring
theorem tAllGates_size (weights : List ℕ) (K L n : ℕ) :
    ((tAllGates weights K L n).map Gate.size).sum = n * (30 * L + 3) := by
  induction n with
  | zero => simp [tAllGates]
  | succ n ih =>
    simp only [tAllGates] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [tGates_size]; ring
theorem template_fold (weights : List ℕ) (K n : ℕ) :
    (List.range n).foldl (tbody weights K)
        (tX1 weights.length, List.replicate (residueBits K) weights.length, []) =
      (⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) n,
          tAllFix weights.length (residueBits K) n⟩,
        tRho weights.length (residueBits K) n,
        tAllQuot weights K (residueBits K) n) := by
  induction n with
  | zero => simp [tAllGates, tAllFix, tAllQuot, tRho, tX1]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [tbody_eq]
    have hdim : (⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) n,
        tAllFix weights.length (residueBits K) n⟩ : Functional).dim = tD weights.length (residueBits K) n := by
      simp only [Functional.dim, List.map_append, List.sum_append, tAllGates_size, tX1, tD,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.size, List.length_nil]
      ring
    rw [hdim]
    simp only [tAllGates, tAllFix, tAllQuot, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, tRho]
    simp
theorem residueTemplate_eq (weights : List ℕ) (K : ℕ) :
    residueTemplate weights K =
      ⟨⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) weights.length,
          tAllFix weights.length (residueBits K) weights.length⟩,
        tRho weights.length (residueBits K) weights.length,
        tAllQuot weights K (residueBits K) weights.length⟩ := by
  rw [residueTemplate_eq_fold, template_fold]
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def extR (d : ℕ) (u w : List ℕ) (K : ℕ) : List Gate × List (ℕ × Bool) × List ℕ × IntLinear :=
  let z := residueTemplate w K
  let rename := fun j => if j < w.length then u.getD j 0 else d + (j - w.length)
  (z.model.gates.map fun g => {g with inputs := g.inputs.map rename},
   z.model.fixings.map (fun ub => (rename ub.1, ub.2)),
   z.digits.map rename, z.quotient.map (fun uz => (rename uz.1, uz.2)))
theorem extendResidue_eq (X : Functional) (u w : List ℕ) (K : ℕ) :
    extendResidue X u w K =
      ⟨⟨X.free, X.choices, X.gates ++ (extR X.dim u w K).1, X.fixings ++ (extR X.dim u w K).2.1⟩,
        (extR X.dim u w K).2.2.1, (extR X.dim u w K).2.2.2⟩ := rfl
def tsz (w : List ℕ) (K : ℕ) : ℕ := 4 + w.length * (30 * residueBits K + 3)
theorem template_size (w : List ℕ) (K : ℕ) :
    ((residueTemplate w K).model.gates.map Gate.size).sum = tsz w K := by
  rw [residueTemplate_eq]
  simp only [List.map_append, List.sum_append, tAllGates_size, tX1, tsz, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.size, List.length_nil]
  simp only [pow_zero]; ring
theorem extR_size (d : ℕ) (u w : List ℕ) (K : ℕ) :
    ((extR d u w K).1.map Gate.size).sum = tsz w K := by
  rw [← template_size]
  simp only [extR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [Gate.size]
theorem foldl_fixOutput (X : Functional) (l : List ℕ) :
    l.foldl (fun Y u => fixOutput Y u false) X = {X with fixings := X.fixings ++ l.map (fun u => (u, false))} := by
  induction l generalizing X with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [fixOutput]
theorem sum_flatMap' {β : Type} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]
def s2body (a : Params) (s : Functional × List (List ℕ) × List IntLinear) (i : ℕ) :
    Functional × List (List ℕ) × List IntLinear :=
  let z := extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod
  ((z.digits.drop a.h).foldl (fun X u => fixOutput X u false) z.model, s.2.1 ++ [z.digits], s.2.2 ++ [z.quotient])
def s2X0 (a : Params) : Functional :=
  ⟨a.m * a.p.sum, (List.range a.m).flatMap fun i =>
    (List.range a.p.length).map fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset, [], []⟩
theorem residueStageTwo_eq_fold (a : Params) :
    residueStageTwo a = (let r := (List.range a.m).foldl (s2body a) (s2X0 a, [], []); ⟨r.1, r.2.1, r.2.2⟩) := by
  unfold residueStageTwo s2body s2X0
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl]
  rfl
def s2base (a : Params) (i : ℕ) : ℕ := a.m * a.p.sum + i * tsz a.freeWeights a.prod
def s2E (a : Params) (i : ℕ) := extR (s2base a i) (a.freeInputs i) a.freeWeights a.prod
theorem s2_fold (a : Params) (n : ℕ) :
    (List.range n).foldl (s2body a) (s2X0 a, [], []) =
      (⟨a.m * a.p.sum, (s2X0 a).choices, (List.range n).flatMap (fun i => (s2E a i).1),
          (List.range n).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩,
        (List.range n).map (fun i => (s2E a i).2.2.1),
        (List.range n).map (fun i => (s2E a i).2.2.2)) := by
  induction n with
  | zero => simp [s2X0]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, s2body, extendResidue_eq, foldl_fixOutput]
    have hdim : (⟨a.m * a.p.sum, (s2X0 a).choices, (List.range n).flatMap (fun i => (s2E a i).1),
        (List.range n).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩
          : Functional).dim = s2base a n := by
      simp only [Functional.dim, List.map_flatMap, sum_flatMap', s2E, extR_size, s2base]
      simp [List.map_const', List.length_range, smul_eq_mul]
    rw [hdim]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, s2E]
theorem residueStageTwo_eq (a : Params) :
    residueStageTwo a =
      ⟨⟨a.m * a.p.sum, (s2X0 a).choices, (List.range a.m).flatMap (fun i => (s2E a i).1),
          (List.range a.m).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩,
        (List.range a.m).map (fun i => (s2E a i).2.2.1),
        (List.range a.m).map (fun i => (s2E a i).2.2.2)⟩ := by
  rw [residueStageTwo_eq_fold, s2_fold]
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
def Hn (a : Params) (r i : ℕ) : ℤ := if h : r < a.r ∧ i < a.m then a.H ⟨r, h.1⟩ ⟨i, h.2⟩ else 0
def tn (a : Params) (j : ℕ) : ℤ := if h : j < a.m then a.t ⟨j, h⟩ else 0
def dn (a : Params) (r : ℕ) : ℤ := ((List.range a.m).map (fun j => Hn a r j * tn a j)).sum % (a.D : ℤ)
theorem map_finRange_val' (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp
def rsW (a : Params) (r : ℕ) : List ℕ :=
  (List.range a.m).flatMap (fun i => (List.range a.h).map (fun l => ((2 ^ l * Hn a r i) % (a.D : ℤ)).toNat))
def rsIns (a : Params) : List ℕ :=
  (List.range a.m).flatMap (fun i => (List.range a.h).map (fun l => ((residueStageTwo a).rho[i]!).getD l 0))
def rsbodyN (a : Params) (X : Functional) (r : ℕ) : Functional :=
  let w := extendResidue X (rsIns a) (rsW a r) a.D
  (List.range w.digits.length).foldl (fun Y l => fixOutput Y w.digits[l]! ((dn a r).toNat.testBit l)) w.model
theorem fin_sum_eq_list {m : ℕ} (f : Fin m → ℤ) :
    ∑ j, f j = ((List.range m).map (fun j => if h : j < m then f ⟨j, h⟩ else 0)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp
  intro i h1 h2; omega
theorem d_eq_dn (a : Params) (r : Fin a.r) : a.d r = dn a r.val := by
  unfold Params.d dn
  rw [fin_sum_eq_list]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp [Hn, tn, hj, r.isLt]
theorem rsW_eq (a : Params) (r : Fin a.r) :
    (List.finRange a.m).flatMap (fun i => (List.range a.h).map (fun l => ((2 ^ l * a.H r i) % (a.D : ℤ)).toNat))
      = rsW a r.val := by
  unfold rsW
  rw [← map_finRange_val' a.m, List.flatMap_map]
  congr 1
  funext i
  simp [Hn, r.isLt, i.isLt]
theorem residueSystem_eq_fold (a : Params) :
    residueSystem a = ⟨(List.range a.r).foldl (rsbodyN a) (residueStageTwo a).model,
      (residueStageTwo a).rho, (residueStageTwo a).kappa⟩ := by
  unfold residueSystem
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl]
  show (⟨_, _, _⟩ : ResidueSystem) = _
  rw [← map_finRange_val' a.r, List.foldl_map]
  congr 2
  funext X r
  unfold rsbodyN rsIns
  rw [rsW_eq, d_eq_dn]
theorem foldl_fixOutput2 {β : Type} (Z : Functional) (l : List β) (f : β → ℕ) (g : β → Bool) :
    l.foldl (fun Y j => fixOutput Y (f j) (g j)) Z = {Z with fixings := Z.fixings ++ l.map (fun j => (f j, g j))} := by
  induction l generalizing Z with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [fixOutput]
def rsDelta (a : Params) : ℕ := 4 + (a.m * a.h) * (30 * residueBits a.D + 3)
def rsbase (a : Params) (r : ℕ) : ℕ := (residueStageTwo a).model.dim + r * rsDelta a
def rsE (a : Params) (r : ℕ) := extR (rsbase a r) (rsIns a) (rsW a r) a.D
def rsFix (a : Params) (r : ℕ) : List (ℕ × Bool) :=
  (rsE a r).2.1 ++ (List.range (rsE a r).2.2.1.length).map (fun l => ((rsE a r).2.2.1[l]!, (dn a r).toNat.testBit l))
theorem rsW_length (a : Params) (r : ℕ) : (rsW a r).length = a.m * a.h := by
  simp [rsW, List.length_flatMap, List.map_const']
theorem rs_fold (a : Params) (n : ℕ) :
    (List.range n).foldl (rsbodyN a) (residueStageTwo a).model =
      ⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range n).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range n).flatMap (rsFix a)⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, rsbodyN, extendResidue_eq]
    have hdim : (⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range n).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range n).flatMap (rsFix a)⟩ : Functional).dim = rsbase a n := by
      simp only [Functional.dim, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap', rsE,
        extR_size, tsz, rsW_length, rsbase]
      simp [List.map_const', List.length_range, smul_eq_mul, rsDelta]
      ring
    rw [hdim, foldl_fixOutput2]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, rsFix, rsE]
theorem residueSystem_eq (a : Params) :
    residueSystem a = ⟨⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range a.r).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range a.r).flatMap (rsFix a)⟩,
      (residueStageTwo a).rho, (residueStageTwo a).kappa⟩ := by
  rw [residueSystem_eq_fold, rs_fold]
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
theorem forIn_id_append {α β : Type} (L : List α) (init : List β) (f : α → List β) :
    (forIn (m := Id) L init (fun a s => pure (ForInStep.yield (s ++ f a)))) = init ++ L.flatMap f := by
  induction L generalizing init with
  | nil => simp; rfl
  | cons a L ih => simp; rfl
theorem forIn_id_append' {α β : Type} (L : List α) (init : List β) (f : α → List β)
    (body : α → List β → Id (ForInStep (List β)))
    (h : ∀ a s, body a s = pure (ForInStep.yield (s ++ f a))) :
    forIn (m := Id) L init body = init ++ L.flatMap f := by
  rw [show body = fun a s => pure (ForInStep.yield (s ++ f a)) from funext fun a => funext fun s => h a s]
  exact forIn_id_append L init f
def auxRow (X : Functional) (j : ℕ) : Clause :=
  ((List.range (2 ^ X.gates[j]!.inputs.length)).map
    (fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def inRow (X : Functional) (j l : ℕ) : Clause :=
  ((⟨X.gates[j]!.inputs[l]!,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter fun v => Nat.testBit v l).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def outRow (X : Functional) (j o : ℕ) : Clause :=
  ((⟨X.base j + o,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter
      fun v => (X.gates[j]!.table[v]!).getD o false).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def gateRows (X : Functional) (j : ℕ) : List Clause :=
  [auxRow X j] ++ (List.range X.gates[j]!.inputs.length).map (inRow X j) ++
    (List.range X.gates[j]!.outputs).map (outRow X j)
theorem functionalExact_clauses (X : Functional) : (functionalExact X).clauses =
    X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))) ++
      (List.range X.gates.length).flatMap (gateRows X) ++
      X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause)) := by
  simp only [functionalExact, Id.run, bind_pure_comp, forIn_id_append]
  rw [forIn_id_append' _ _ (gateRows X)]
  · rfl
  · intro j s
    simp only [gateRows, auxRow, inRow, outRow, List.append_assoc, List.map_eq_flatMap]
    change Id.run _ = Id.run _
    simp only [Id.run_bind, Id.run_map, Id.run_pure]
    simp only [Id.run, List.append_assoc]
def gc (g : Gate) : ℕ := 2 ^ g.inputs.length + g.inputs.length * (1 + 2 ^ g.inputs.length) +
  g.outputs * (1 + 2 ^ g.inputs.length)
theorem sum_map_le {β : Type} (l : List β) (f g : β → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
theorem sum_map_const_le {β : Type} (l : List β) (f : β → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ c * l.length := by
  have := sum_map_le l f (fun _ => c) h
  simpa [List.map_const', List.sum_replicate, mul_comm] using this
theorem range_getElem!_map {β : Type} [Inhabited β] (l : List β) (F : β → ℕ) :
    (List.range l.length).map (fun j => F l[j]!) = l.map F := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp at h1
  simp [List.getElem!_eq_getElem?_getD, h1]
theorem card_inRow (X : Functional) (j l : ℕ) :
    (inRow X j l).card ≤ 1 + 2 ^ X.gates[j]!.inputs.length := by
  unfold inRow
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_cons, List.length_map]
  have := List.length_filter_le (fun v => Nat.testBit v l) (List.range (2 ^ X.gates[j]!.inputs.length))
  rw [List.length_range] at this; omega
theorem card_outRow (X : Functional) (j o : ℕ) :
    (outRow X j o).card ≤ 1 + 2 ^ X.gates[j]!.inputs.length := by
  unfold outRow
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_cons, List.length_map]
  have := List.length_filter_le (fun v => (X.gates[j]!.table[v]!).getD o false)
    (List.range (2 ^ X.gates[j]!.inputs.length))
  rw [List.length_range] at this; omega
theorem card_gateRows (X : Functional) (j : ℕ) :
    ((gateRows X j).map Finset.card).sum ≤ gc X.gates[j]! := by
  unfold gateRows gc
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.map_map]
  have h1 : (auxRow X j).card ≤ 2 ^ X.gates[j]!.inputs.length := by
    unfold auxRow; refine (List.toFinset_card_le _).trans ?_; simp
  have h2 := sum_map_const_le (List.range X.gates[j]!.inputs.length) (Finset.card ∘ inRow X j) _
    (fun l _ => card_inRow X j l)
  have h3 := sum_map_const_le (List.range X.gates[j]!.outputs) (Finset.card ∘ outRow X j) _
    (fun o _ => card_outRow X j o)
  simp only [List.length_range] at h2 h3
  nlinarith
theorem small_cost (g : Gate) (h1 : g.inputs.length ≤ 3) (h2 : g.outputs ≤ 2) : g.size + gc g ≤ 63 := by
  unfold Gate.size gc
  generalize g.inputs.length = k at *
  generalize g.outputs = o at *
  interval_cases k <;> interval_cases o <;> norm_num
theorem count_general (X : Functional) (hX : ∀ g ∈ X.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) :
    (functionalExact X).N + literalCount (functionalExact X) ≤
      X.free + (X.choices.map Finset.card).sum + 63 * X.gates.length + X.fixings.length := by
  have hN : (functionalExact X).N = X.dim := rfl
  unfold literalCount
  rw [hN, functionalExact_clauses]
  simp only [List.map_append, List.sum_append, List.map_map]
  have hc : (X.choices.map (Finset.card ∘ fun I => I.image (fun u => (⟨u,true⟩ : Literal)))).sum ≤
      (X.choices.map Finset.card).sum := sum_map_le _ _ _ (fun I _ => Finset.card_image_le)
  have hf : (X.fixings.map (Finset.card ∘ fun ub => ({⟨ub.1,ub.2⟩} : Clause))).sum = X.fixings.length := by
    have := sum_map_le X.fixings (Finset.card ∘ fun ub => ({⟨ub.1,ub.2⟩} : Clause)) (fun _ => 1)
      (fun _ _ => by simp)
    have h2 := sum_map_le X.fixings (fun _ => 1) (Finset.card ∘ fun ub => ({⟨ub.1,ub.2⟩} : Clause))
      (fun _ _ => by simp)
    simp [List.map_const', List.sum_replicate] at this h2; omega
  have hg : (((List.range X.gates.length).flatMap (gateRows X)).map Finset.card).sum ≤
      (X.gates.map gc).sum := by
    rw [List.map_flatMap, ← range_getElem!_map X.gates gc]
    induction (List.range X.gates.length) with
    | nil => simp
    | cons j l ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (card_gateRows X j) ih
  have hs : (X.gates.map Gate.size).sum + (X.gates.map gc).sum ≤ 63 * X.gates.length := by
    have := sum_map_const_le X.gates (fun g => g.size + gc g) 63 (fun g hg => small_cost g (hX g hg).1 (hX g hg).2)
    rw [List.sum_map_add] at this; exact this
  have hd : X.dim = X.free + (X.gates.map Gate.size).sum := rfl
  omega
end ChvatalOneHard398.SAT.CNT
namespace ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
theorem len_flatMap_le {β γ : Type} (l : List β) (f : β → List γ) (c : ℕ) (h : ∀ x ∈ l, (f x).length ≤ c) :
    (l.flatMap f).length ≤ c * l.length := by
  rw [List.length_flatMap]
  exact sum_map_const_le l (fun x => (f x).length) c h
theorem tGates_length (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) :
    (tGates weights K L i rho d).length = 3 * L + 1 := by
  simp [tGates]; ring
theorem tAllGates_length (weights : List ℕ) (K L n : ℕ) :
    (tAllGates weights K L n).length = n * (3 * L + 1) := by
  simp [tAllGates, List.length_flatMap, tGates_length, List.map_const', List.sum_replicate]
theorem tAllFix_length (k L n : ℕ) : (tAllFix k L n).length = 2 * n := by
  simp [tAllFix, List.length_flatMap, tFix, List.map_const', List.sum_replicate]; ring
theorem tRho_length (k L n : ℕ) : (tRho k L n).length = L := by
  unfold tRho; split_ifs <;> simp
theorem tGates_small (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) :
    ∀ g ∈ tGates weights K L i rho d, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2 := by
  intro g hg
  simp only [tGates, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ((⟨l, _, rfl⟩ | ⟨l, _, rfl⟩) | rfl) | ⟨l, _, rfl⟩ <;> simp [arithGate]
theorem template_small (w : List ℕ) (K : ℕ) :
    ∀ g ∈ (residueTemplate w K).model.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2 := by
  rw [residueTemplate_eq]
  intro g hg
  simp only [List.mem_append, tX1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | hg
  · simp
  · simp
  · simp only [tAllGates, List.mem_flatMap] at hg
    obtain ⟨i, _, hi⟩ := hg
    exact tGates_small _ _ _ _ _ _ g hi
theorem extR_gates_length (d : ℕ) (u w : List ℕ) (K : ℕ) :
    (extR d u w K).1.length = 2 + w.length * (3 * residueBits K + 1) := by
  simp only [extR, List.length_map]
  rw [residueTemplate_eq]
  simp [tX1, tAllGates_length]; ring
theorem extR_small (d : ℕ) (u w : List ℕ) (K : ℕ) :
    ∀ g ∈ (extR d u w K).1, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2 := by
  intro g hg
  simp only [extR, List.mem_map] at hg
  obtain ⟨g0, h0, rfl⟩ := hg
  have := template_small w K g0 h0
  simpa using this
theorem extR_fix_length (d : ℕ) (u w : List ℕ) (K : ℕ) :
    (extR d u w K).2.1.length = 2 * w.length := by
  simp only [extR, List.length_map]
  rw [residueTemplate_eq]
  simp [tAllFix_length]
theorem extR_digits_length (d : ℕ) (u w : List ℕ) (K : ℕ) :
    (extR d u w K).2.2.1.length = residueBits K := by
  simp only [extR, List.length_map]
  rw [residueTemplate_eq]
  simp [tRho_length]
theorem sum_range_getElem! (p : List ℕ) : ((List.range p.length).map (fun j => p[j]!)).sum = p.sum := by
  have := range_getElem!_map p id
  simp only [id] at this
  rw [this, List.map_id]
theorem freeWeights_length (a : Params) : a.freeWeights.length = a.p.sum := by
  unfold Params.freeWeights
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact sum_range_getElem! a.p
theorem choices_card (a : Params) : ((s2X0 a).choices.map Finset.card).sum ≤ a.p.sum * a.m := by
  unfold s2X0
  simp only [List.map_flatMap, sum_flatMap']
  have := sum_map_const_le (List.range a.m)
    (fun i => (((List.range a.p.length).map fun j =>
      ((List.range a.p[j]!).map (a.freeID i j)).toFinset).map Finset.card).sum) a.p.sum ?_
  · simpa using this
  · intro i _
    rw [← sum_range_getElem! a.p, List.map_map]
    apply sum_map_le
    intro j _
    refine (List.toFinset_card_le _).trans ?_
    simp
theorem residueBits_le (K : ℕ) (hK : 1 ≤ K) : residueBits K ≤ Nat.log 2 K + 2 := by
  unfold residueBits
  have : Nat.log 2 (2 * K - 1) ≤ Nat.log 2 (2 * K) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (2 * K) = Nat.log 2 K + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  omega
theorem arith1 (S L l : ℕ) (hL : L ≤ l) (hl : 2 ≤ l) (hS : 1 ≤ S) :
    63 * (2 + S * (3 * L + 1)) + (2 * S + L) ≤ 396 * (S * l) := by
  nlinarith [Nat.mul_le_mul_left S hL, Nat.mul_le_mul hS hl]
theorem model_eq (a : Params) : (residueSystem a).model =
    ⟨a.m * a.p.sum, (s2X0 a).choices,
      (List.range a.m).flatMap (fun i => (s2E a i).1) ++ (List.range a.r).flatMap (fun r => (rsE a r).1),
      (List.range a.m).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false))) ++
        (List.range a.r).flatMap (rsFix a)⟩ := by
  rw [residueSystem_eq]
  simp only
  rw [residueStageTwo_eq]
theorem residue_formula_count' (a : Params) (ha : a.Valid) :
    (functionalExact (residueSystem a).model).N +
      literalCount (functionalExact (residueSystem a).model) ≤ formulaBound a := by
  obtain ⟨hm, hr, hh, hD, hp2, _, hprod, _⟩ := ha
  have hsmall : ∀ g ∈ (residueSystem a).model.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2 := by
    rw [model_eq]
    intro g hg
    simp only [List.mem_append, List.mem_flatMap] at hg
    rcases hg with ⟨i, _, hi⟩ | ⟨r, _, hi⟩
    · exact extR_small _ _ _ _ g hi
    · exact extR_small _ _ _ _ g hi
  have hc := count_general _ hsmall
  rw [model_eq] at hc
  simp only [List.length_append] at hc
  have hch := choices_card a
  set S := a.p.sum with hSdef
  set L := residueBits a.prod
  set L' := residueBits a.D
  have g2 : ((List.range a.m).flatMap (fun i => (s2E a i).1)).length ≤ (2 + S * (3 * L + 1)) * a.m := by
    have := len_flatMap_le (List.range a.m) (fun i => (s2E a i).1) (2 + S * (3 * L + 1)) (fun i _ => by
      simp only [s2E]; rw [extR_gates_length, freeWeights_length])
    simpa using this
  have g3 : ((List.range a.r).flatMap (fun r => (rsE a r).1)).length ≤ (2 + (a.m * a.h) * (3 * L' + 1)) * a.r := by
    have := len_flatMap_le (List.range a.r) (fun r => (rsE a r).1) (2 + (a.m * a.h) * (3 * L' + 1)) (fun r _ => by
      simp only [rsE]; rw [extR_gates_length, rsW_length])
    simpa using this
  have f2 : ((List.range a.m).flatMap (fun i => (s2E a i).2.1 ++
      ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))).length ≤ (2 * S + L) * a.m := by
    have := len_flatMap_le (List.range a.m) (fun i => (s2E a i).2.1 ++
      ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false))) (2 * S + L) (fun i _ => by
        simp only [List.length_append, List.length_map, List.length_drop, s2E]
        rw [extR_fix_length, extR_digits_length, freeWeights_length]; omega)
    simpa using this
  have f3 : ((List.range a.r).flatMap (rsFix a)).length ≤ (2 * (a.m * a.h) + L') * a.r := by
    have := len_flatMap_le (List.range a.r) (rsFix a) (2 * (a.m * a.h) + L') (fun r _ => by
      simp only [rsFix, List.length_append, List.length_map, List.length_range, rsE]
      rw [extR_fix_length, extR_digits_length, rsW_length])
    simpa using this
  have hpne : a.p ≠ [] := by
    intro h0
    have : a.prod = 1 := by simp [Params.prod, h0]
    have h2 : 2 ≤ 2 ^ a.h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) hh
    omega
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil a.p hpne
  have hS : 1 ≤ S := le_trans (by have := hp2 q hq; omega) (List.le_sum_of_mem hq)
  have hprod1 : 1 ≤ a.prod := by
    have : 1 ≤ 2 ^ a.h := Nat.one_le_two_pow
    omega
  have hL := residueBits_le a.prod hprod1
  have hL' := residueBits_le a.D (by omega)
  have hlog : 2 ≤ Nat.log 2 a.prod + 2 := by omega
  have hlog' : 2 ≤ Nat.log 2 a.D + 2 := by omega
  have hmh : 1 ≤ a.m * a.h := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have A1 := arith1 S L (Nat.log 2 a.prod + 2) hL hlog hS
  have A2 := arith1 (a.m * a.h) L' (Nat.log 2 a.D + 2) hL' hlog' hmh
  have B1 := Nat.mul_le_mul_right a.m A1
  have B2 := Nat.mul_le_mul_right a.r A2
  have hFB : formulaBound a = 2 * a.m * S + 66 * (6 * a.m * S * (Nat.log 2 a.prod + 2) +
      6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2)) := rfl
  rw [hFB, model_eq]
  have e1 : 396 * (S * (Nat.log 2 a.prod + 2)) * a.m = 66 * (6 * a.m * S * (Nat.log 2 a.prod + 2)) := by ring
  have e2 : 396 * (a.m * a.h * (Nat.log 2 a.D + 2)) * a.r =
      66 * (6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2)) := by ring
  have e3 : (63 * (2 + S * (3 * L + 1)) + (2 * S + L)) * a.m =
      63 * ((2 + S * (3 * L + 1)) * a.m) + (2 * S + L) * a.m := by ring
  have e4 : (63 * (2 + a.m * a.h * (3 * L' + 1)) + (2 * (a.m * a.h) + L')) * a.r =
      63 * ((2 + a.m * a.h * (3 * L' + 1)) * a.r) + (2 * (a.m * a.h) + L') * a.r := by ring
  rw [e1, e3] at B1
  rw [e2, e4] at B2
  have hmS : S * a.m = a.m * S := Nat.mul_comm _ _
  linarith
end ChvatalOneHard398.SAT.CNT
open ChvatalOneHard398.SAT
theorem solution (a : Params) (ha : a.Valid) :
    (functionalExact (residueSystem a).model).N +
      literalCount (functionalExact (residueSystem a).model) ≤ formulaBound a :=
  ChvatalOneHard398.SAT.CNT.residue_formula_count' a ha
