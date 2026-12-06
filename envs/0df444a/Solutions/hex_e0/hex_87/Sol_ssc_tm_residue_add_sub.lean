-- Prove2me | solution 1 for ssc_tm_residue_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:16.215506+00:00
-- url     : https://prove2.me/submissions/6a48bc06-6495-436a-a601-68ee026e23b8

import Definitions.hex_8b.hex_e6.Def_SscModularWords
import Theorems.hex_ae.hex_47.Thm_ssc_tm_binary_add
import Mathlib.Data.ZMod.Basic

open Ssc Ssc.WordArithmetic

theorem solution (sub : Bool) (x y : List Bool) (len : x.length=y.length) :
    let R := ZMod (2^x.length)
    (bitsValue (addWord sub x y) : R) =
      if sub then (bitsValue x:R)-(bitsValue y:R) else (bitsValue x:R)+(bitsValue y:R) := by
  dsimp only
  let ps := operands sub (x.zip y)
  let z := addPairs ps sub
  let R := ZMod (2^x.length)
  have price := (ssc_tm_binary_add ps sub [] [] 0).2.2.2
  change bitsValue (z.1.map Prod.snd)+(if z.2 then 2^ps.length else 0)=
      bitsValue (ps.map Prod.fst)+bitsValue (ps.map Prod.snd)+(if sub then 1 else 0) at price
  have fold := congrArg (fun u : ℕ => (u:R)) price
  simp only [Nat.cast_add] at fold
  have same : ps.length=x.length := by simp [ps,operands,len]
  have mod : ((2^x.length:ℕ):R)=0 := ZMod.natCast_self _
  have high : ((if z.2 then 2^ps.length else 0:ℕ):R)=0 := by cases h : z.2 <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.cast_zero,same,mod]
  rw [high,add_zero] at fold
  have first : ps.map Prod.fst=x := by simpa [ps,operands,List.map_map,Function.comp_def] using List.map_fst_zip len.le
  rw [first] at fold
  change (bitsValue (z.1.map Prod.snd):R)=_
  rw [fold]
  cases sub with
  | false =>
    have second : ps.map Prod.snd=y := by simpa [ps,operands,List.map_map,Function.comp_def] using List.map_snd_zip len.ge
    simp [second]
  | true =>
    have second : ps.map Prod.snd=y.map (! ·) := by
      have h := congrArg (List.map (! ·)) (List.map_snd_zip len.ge)
      simpa [ps,operands,List.map_map,Function.comp_def] using h
    have inverse := congrArg (fun a : ℕ => (a:R)) (complement y)
    simp only [Nat.cast_add,Nat.cast_one,←len,mod] at inverse
    simp only [second,if_true,Nat.cast_one]
    linear_combination inverse
