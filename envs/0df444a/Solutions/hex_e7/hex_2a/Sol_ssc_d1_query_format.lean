-- Prove2me | solution 1 for ssc_d1_query_format
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.126963+00:00
-- url     : https://prove2.me/submissions/df947e52-f875-4747-937a-125725edaffd

import Definitions.hex_b7.hex_c1.Def_SscContraction
namespace CallQueryProof
open Ssc Ssc.D1

private theorem cleanUnary (n : ℕ) : Symbol.blank∉unary n := by simp [unary]
private theorem cleanBits (l : List Bool) : Symbol.blank∉l.map bit := by
  intro h
  obtain ⟨b,_,hb⟩ := List.mem_map.mp h
  cases b <;> simp [bit] at hb

private theorem cleanConcat {α : Type} (l : List α) (f : α → List Symbol)
    (clean : ∀ i, Symbol.blank∉f i) : Symbol.blank∉l.flatMap f := by
  intro h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  exact clean i hi

private theorem cleanVertex {e : ℕ} (port : List (Fin e)) (desc : List Bool) :
    Symbol.blank∉encodeTensorVertex port desc := by
  simp [encodeTensorVertex,cleanUnary,cleanConcat port (fun j => unary j.val) (fun j => cleanUnary j.val),cleanBits]

private theorem cleanNetwork (I : Input) : Symbol.blank∉encode I := by
  simp [encode,encodePortNetwork,cleanUnary,cleanConcat _ _ (fun i => cleanVertex (I.leftPort i) (I.leftDescription i)),
    cleanConcat _ _ (fun i => cleanVertex (I.rightPort i) (I.rightDescription i))]

private theorem clean (I : Input) (v : Vertex I) (args : List Bool) : Symbol.blank∉query I v args := by
  cases v <;> simp [query,cleanNetwork,cleanUnary,cleanBits]


end CallQueryProof

theorem solution (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool) (positive : 0<I.s) :
    Ssc.Symbol.blank∉Ssc.D1.query I v args ∧ (Ssc.D1.query I v args).headD .blank=.one := by
  refine ⟨CallQueryProof.clean I v args,?_⟩
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simp [Ssc.D1.query,Ssc.D1.encode,Ssc.encodePortNetwork,Ssc.unary,hs,List.replicate_succ]
