-- Prove2me | Theorems.hex_23.hex_4d.Thm_MinDegST_Reg_prog2_spec
-- name    : MinDegST.Reg.prog2_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:43.806334+00:00
-- url     : https://prove2.me/theorems/234d14c7-9cc1-5fa7-90a3-aecf507dab50
-- title:
--   Specification of the region program for a list of molecules
-- statement:
--   Let the input consist of a graph on $n$ vertices (edge list), a bound $k$, a forest (edge list) and at most $n$ pairwise disjoint molecules, each rooted at its first vertex. With zeros beyond the input and a value bound $V\ge 200(n+|I|)+2000$, `prog2` terminates within $20000(size(n)+2)(n+|es|+|fs|)+20000$ steps and outputs the number of regions followed by the encodings of all regions of all molecules, where the regions of each molecule form a final state of the merging procedure on that molecule.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem prog2_spec {V n k : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
    {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}
    (hkn : k ≤ n) (hN : ms.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hfl : ∀ v < n, (eadj fs v).Nodup)
    (hok : ∀ j (h : j < ms.length), MolOK n (eadj fs) (ms[j]) (T j) (pr j) (dep j) (path j))
    (hd : ∀ i < ms.length, ∀ j < ms.length, i ≠ j → Disjoint (T i) (T j))
    (I : List ℕ) (hI : I = input2 n es k fs ms)
    (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I) (hzero : ∀ a, I.length < a → σ a = 0)
    (hb : Bounded V σ) (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog2 σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * (n + es.length + fs.length) + 20000 ∧
      ∃ f : ℕ → List (List ℕ),
        (∀ j < ms.length,
          Regions (eadj es) (path j) (T j) (fun v => (eadj fs v).length ≤ k) (f j)) ∧
        (∀ R ∈ (List.range ms.length).flatMap f, R.Nodup ∧ ∀ v ∈ R, v < n) ∧
        (((List.range ms.length).flatMap f).map List.toFinset).Nodup ∧
        σ' 0 = ((((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f)).length : ℤ) ∧
        Seg σ' 1 (((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f))) := by sorry

end MinDegST.Reg
