-- Prove2me | solution 1 for OAI.TuringRigidity.SetModelCountability.persistent_countable_extensions
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-28T01:36:37.658874+00:00
-- url     : https://prove2.me/submissions/ba98c7bf-3e30-412c-9052-71e715e868f7

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_c3.hex_b1.Def_DegreeRigidity
import Definitions.hex_a5.hex_49.Def_OAIQ064A008
import Theorems.hex_2f.hex_1a.Thm_OAI_TuringRigidity_PersistentRestrictionCode_restriction
import Theorems.hex_e8.hex_67.Thm_OAI_TuringRigidity_SetModelPersistence_persistent_decoding

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Effective_UniformOracle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity
open Encodable

namespace UniformOracle
variable {O : Set (ℕ →. ℕ)}

private theorem flag_primrec : Primrec flag := by
  apply (Primrec.cond (Primrec.option_isSome.comp (Primrec.option_getD_default.comp (Primrec.decode (α := Option ℕ))))
    (Primrec.const 0) (Primrec.const 1)).of_eq
  intro n
  change (cond ((decode (α := Option ℕ) n).getD none).isSome 0 1) = _
  cases hh : ((decode (α := Option ℕ) n).getD none).isSome <;> simp only [flag,hh] <;> rfl
private theorem answer_primrec : Primrec answer :=
  Primrec.option_getD_default.comp (Primrec.option_getD_default.comp Primrec.decode)

theorem total_search {E : ℕ → ℕ → Option ℕ}
    (hE : Nat.RecursiveIn O (fun z => Part.some (encode (E (Nat.unpair z).1 (Nat.unpair z).2))))
    (f : ℕ → ℕ) (hsound : ∀ n m a, a ∈ E n m → a = f n)
    (hcomplete : ∀ n, ∃ m a, a ∈ E n m) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) := by
  have hflag := total_comp (total_primrec flag_primrec) hE
  have hfind := Nat.RecursiveIn.rfind hflag
  have hpair := Nat.RecursiveIn.pair (total_primrec Primrec.id) hfind
  have hrun := Nat.RecursiveIn.comp (total_primrec answer_primrec)
    (Nat.RecursiveIn.comp hE hpair)
  apply hrun.of_eq_tot
  intro n
  have hex : ∃ m, (E n m).isSome = true := by
    obtain ⟨m,a,ha⟩ := hcomplete n
    exact ⟨m, Option.isSome_iff_exists.mpr ⟨a,ha⟩⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hm
  have hval : a = f n := hsound n m a ha
  have hmem : m ∈ Nat.rfind (fun k =>
      (fun v : ℕ => decide (v=0)) <$> Part.some (flag (encode (E n k)))) := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp [flag, m, hm]
    · intro k hk
      have hk' : (E n k).isSome = false := Bool.eq_false_iff.mpr (Nat.find_min hex hk)
      simp [flag, hk']
  apply Part.mem_bind_iff.mpr
  refine ⟨encode (E n m), ?_, ?_⟩
  · apply Part.mem_bind_iff.mpr
    refine ⟨Nat.pair n m, ?_, ?_⟩
    · simp only [Seq.seq]
      apply Part.mem_bind_iff.mpr
      refine ⟨Nat.pair n, (Part.mem_map_iff _).mpr ⟨n,Part.mem_some _,rfl⟩, ?_⟩
      exact (Part.mem_map_iff _).mpr ⟨m,by simpa only [Nat.unpair_pair] using hmem,rfl⟩
    · simp
  · have hea : E n m = some a := Option.mem_def.mp ha
    apply Part.mem_some_iff.mpr
    rw [hea]
    simpa only [answer, Encodable.encodek, Option.getD_some] using hval.symm

theorem trial_recursive (g : ℕ → ℕ) (c : Nat.Partrec.Code) :
    Nat.RecursiveIn {fun n => Part.some (g n)}
      (fun z => Part.some (encode (trial g c (Nat.unpair z).1 (Nat.unpair z).2))) := by
  have hm := (total_primrec (O := {fun n => Part.some (g n)})) (Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.snd.comp Primrec.unpair)))
  have hk := (total_primrec (O := {fun n => Part.some (g n)})) (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp Primrec.unpair)))
  have hn := (total_primrec (O := {fun n => Part.some (g n)})) (Primrec.fst.comp Primrec.unpair)
  have hp := total_comp (prefix_recursive g) hm
  have he := (total_primrec (O := {fun n => Part.some (g n)})) (Primrec.encode.comp
    (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
        (Primrec.snd.comp Primrec.unpair))))
  exact (total_comp he (total_pair hk (total_pair hp hn))).of_eq (fun z => by
    simp [trial])

end UniformOracle
end TuringRigidity

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_ArithmeticHierarchy
attribute [-instance] _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableCertificate _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableReads _root_.OAI.TuringRigidity.IndexMatrix.instDecidableValidMatrix _root_.OAI.TuringRigidity.OrderNormalForm.instDecidableOrderMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.ArithmeticHierarchy
open UniformOracle

theorem Form.switch {Y n s P} (h : Form Y n (!s) P) : Form Y (n+1) s P := by
  refine ⟨fun v => P (Nat.unpair v).1, h.comp (Primrec.fst.comp Primrec.unpair), ?_⟩
  intro x
  cases s <;> simp [Quant]

end TuringRigidity.ArithmeticHierarchy

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Effective_TableIndices
attribute [-instance] _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableCertificate _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableReads _root_.OAI.TuringRigidity.IndexMatrix.instDecidableValidMatrix _root_.OAI.TuringRigidity.OrderNormalForm.instDecidableOrderMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.TableIndices
open Encodable UniformOracle CommonIdeal

theorem represents_reduces {Y A : Oracle} {d : Nat.Partrec.Code} (h : Represents Y d A) :
    Reduces A Y := by
  apply RecursiveIn.iff_nat.mpr
  exact total_search (trial_recursive (fun k => bit (Y k)) d) (fun n => bit (A n)) h.1 h.2

theorem reduces_iff_represents (A Y : Oracle) :
    Reduces A Y ↔ ∃ d : Nat.Partrec.Code, Represents Y d A :=
  ⟨reduces_represents, fun ⟨_, h⟩ => represents_reduces h⟩

end TuringRigidity.TableIndices

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_UniformArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.UniformArithmetic
open Encodable

theorem Arith.iff {P Q} (hP : Arith P) (hQ : Arith Q) :
    Arith (fun O v => P O v ↔ Q O v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun _ _ => iff_def.symm)

end TuringRigidity.UniformArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_ArithmeticOracles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.UniformArithmetic
open Encodable UniformOracle CommonIdeal IndexMatrix TableIndices OracleJump EncodedForcing
noncomputable section

theorem ArithmeticOracle.comp {B : OracleFamily} (hB : ArithmeticOracle B)
    {f : ℕ → ℕ} (hf : Primrec f) : ArithmeticOracle (fun O v => B O (f v)) := by
  exact query_at hB (hf.comp left_primrec) right_primrec

theorem column_arith {B : OracleFamily} (hB : ArithmeticOracle B)
    {k : ℕ → ℕ} (hk : Primrec k) :
    ArithmeticOracle (fun O v => columns (B O v) (k v)) :=
  query_at hB left_primrec (Primrec₂.natPair.comp (hk.comp left_primrec) right_primrec)

theorem halts_arith {B : OracleFamily} (hB : ArithmeticOracle B)
    {c e n : ℕ → ℕ} (hc : Primrec c) (he : Primrec e) (hn : Primrec n) :
    Arith (fun O v => Halts (B O (c v)) (e v) (n v)) := by
  have h := (run_arith hB (hc.comp (left_primrec.comp left_primrec))
    (he.comp (left_primrec.comp left_primrec))
    (hn.comp (left_primrec.comp left_primrec)) (right_primrec.comp left_primrec)
    right_primrec).ex.ex
  exact h.congr (fun _ _ => by simp only [Halts,left,right,Nat.unpair_pair,Option.mem_def])

theorem jump_arith {B : OracleFamily} (hB : ArithmeticOracle B) :
    ArithmeticOracle (fun O v => jump (B O v)) :=
  (halts_arith hB left_primrec (left_primrec.comp right_primrec)
    (right_primrec.comp right_primrec)).congr (fun _ _ => by simp [jump])

end
end TuringRigidity.UniformArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_ArithmeticRelations
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.UniformArithmetic
open Encodable CommonIdeal IndexMatrix TableIndices OracleJump
noncomputable section

theorem represents_arith {A B : OracleFamily} (hA : ArithmeticOracle A)
    (hB : ArithmeticOracle B) {e : ℕ → ℕ} (he : Primrec e) :
    Arith (fun O v => Represents (B O v) (machine (e v)) (A O v)) := by
  let c := left_primrec.comp (left_primrec.comp left_primrec)
  let n := right_primrec.comp (left_primrec.comp left_primrec)
  let z := right_primrec.comp left_primrec
  have hr := run_arith hB c (he.comp c) n z right_primrec
  have hb := bit_equal hA c n right_primrec
  have h := ((hr.imp hb).all.all.all).and ((hr.and hb).ex.ex.all)
  apply h.congr
  intro O v
  simp only [left,right,Nat.unpair_pair]
  constructor
  · rintro ⟨hs,ht⟩
    exact ⟨fun n z a ha => hs n z a (Option.mem_def.mp ha),
      fun n => by obtain ⟨z,a,ha,_⟩ := ht n; exact ⟨z,a,Option.mem_def.mpr ha⟩⟩
  · rintro ⟨hs,ht⟩
    exact ⟨fun n z a ha => hs n z a (Option.mem_def.mpr ha),
      fun n => by obtain ⟨z,a,ha⟩ := ht n; exact ⟨z,a,Option.mem_def.mp ha,hs n z a ha⟩⟩

theorem reduces_arith {A B : OracleFamily} (hA : ArithmeticOracle A)
    (hB : ArithmeticOracle B) : Arith (fun O v => Reduces (A O v) (B O v)) := by
  have h := (represents_arith (hA.comp left_primrec) (hB.comp left_primrec) right_primrec).ex
  apply h.congr
  intro O v
  simp only [left,right,Nat.unpair_pair]
  rw [reduces_iff_represents]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨machine e,he⟩
  · rintro ⟨e,he⟩
    exact ⟨encode e,by simpa using he⟩

theorem degree_equal_arith {A B : OracleFamily} (hA : ArithmeticOracle A)
    (hB : ArithmeticOracle B) : Arith (fun O v => degree (A O v) = degree (B O v)) :=
  ((reduces_arith hA hB).and (reduces_arith hB hA)).congr
    (fun O v => (degree_eq_iff (A O v) (B O v)).symm)

end
end TuringRigidity.UniformArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_CountableBound
attribute [-instance] _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableCertificate _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableReads _root_.OAI.TuringRigidity.IndexMatrix.instDecidableValidMatrix _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier _root_.OAI.TuringRigidity.OrderNormalForm.instDecidableOrderMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.CountableBound
open UniformOracle

theorem reduces_sum (A : ℕ → Oracle) (k : ℕ) : Reduces (A k) (sum A) := by
  apply RecursiveIn.iff_nat.mpr
  have hO : Nat.RecursiveIn {oracleFunction (sum A)} (oracleFunction (sum A)) :=
    .oracle _ (Set.mem_singleton _)
  have h := _root_.OAI.TuringRigidity.UniformOracle.total_comp hO (_root_.OAI.TuringRigidity.UniformOracle.total_pair (_root_.OAI.TuringRigidity.UniformOracle.total_primrec (Primrec.const k)) (_root_.OAI.TuringRigidity.UniformOracle.total_primrec Primrec.id))
  exact h.of_eq (fun n => by simp [oracleFunction, sum])

theorem countable_bounded (S : Set Degree) (hS : S.Countable) :
    ∃ b : Degree, ∀ x ∈ S, x ≤ b := by
  by_cases hne : S.Nonempty
  · obtain ⟨f, hf⟩ := hS.exists_eq_range hne
    choose A hA using (fun n => degree_surjective (f n))
    refine ⟨degree (sum A), ?_⟩
    intro x hx
    rw [hf] at hx
    obtain ⟨n, rfl⟩ := hx
    rw [← hA n]
    exact reduces_sum A n
  · exact ⟨⊥, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

end TuringRigidity.CountableBound

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_JumpProperties
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.OracleJump
open Encodable UniformOracle CommonIdeal TableIndices IndexMatrix ArithmeticHierarchy

theorem degreeJump_mono : Monotone degreeJump := by
  intro x y h
  obtain ⟨Y,rfl⟩ := degree_surjective x
  obtain ⟨Z,rfl⟩ := degree_surjective y
  exact jump_mono h

end TuringRigidity.OracleJump

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_JumpIdeal
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.JumpIdeal
open OracleJump IdealInterpretation IdealLocality PersistentRestrictions PersistentLocality GlobalLocality
noncomputable section

theorem includes (x : Degree) : x ∈ (generated x).carrier := ⟨0,le_rfl⟩

theorem closed (x : Degree) : JumpClosed (ideal (generated x)) := by
  intro y hy
  obtain ⟨n,hn⟩ := hy
  exact ⟨n+1,degreeJump_mono hn⟩

end
end TuringRigidity.JumpIdeal

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Constructibility_PersistentCountability
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.PersistentCountability
open EncodedForcing OracleJump ArithmeticHierarchy PersistentRestrictions PersistentPresentation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem presentation_exists (I : CountableIdeal) : ∃ H, Presented I H := by
  obtain ⟨f,hf⟩ := I.countable.exists_eq_range I.nonempty
  choose A hA using (fun n => degree_surjective (f n))
  refine ⟨CountableBound.sum A,fun x => ?_⟩
  have hc (k : ℕ) : columns (CountableBound.sum A) k = A k := by
    funext n
    simp only [columns,CountableBound.sum,Nat.unpair_pair]
  simp only [hc,hA,hf,Set.mem_range]

theorem graphOracle_injective {I : CountableIdeal} {H : Oracle}
    (hpres : Presented I H) : Function.Injective (graphOracle hpres) := by
  intro ρ σ he
  apply OrderIso.ext
  funext x
  obtain ⟨n,hn⟩ := (hpres x.val).mp x.property
  obtain ⟨j,hj⟩ := (hpres (ρ x).val).mp (ρ x).property
  have hx : entry hpres n = x := Subtype.ext hn
  have hp : Graph ρ hpres (Nat.pair n j) := by
    simp only [PersistentPresentation.Graph,Nat.unpair_pair,hx,hj]
  have hq : Graph σ hpres (Nat.pair n j) := by
    by_contra hn
    have hh := congrFun he (Nat.pair n j)
    simp only [graphOracle,decide_eq_true hp,decide_eq_false hn] at hh
    cases hh
  apply Subtype.ext
  simpa only [PersistentPresentation.Graph,Nat.unpair_pair,hx,hj] using hq.symm

theorem graphOracle_reduces {I : CountableIdeal} {H Y : Oracle}
    (hpres : Presented I H) (ρ : I ≃o I) (h : RecursivePred Y (Graph ρ hpres)) :
    Reduces (graphOracle hpres ρ) Y := by
  apply RecursiveIn.iff_nat.mpr
  exact h.of_eq (fun n => by simp [oracleFunction,graphOracle])

theorem arithmetic_maps_countable {I : CountableIdeal} {H : Oracle}
    (hpres : Presented I H) (Y : Oracle) :
    {ρ : I ≃o I | RecursivePred Y (Graph ρ hpres)}.Countable := by
  apply ((countable_reduces Y).preimage (graphOracle_injective hpres)).mono
  intro ρ hρ
  exact graphOracle_reduces hpres ρ hρ

end
end TuringRigidity.PersistentCountability

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Constructibility_PersistentExtension
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.PersistentExtension
open EncodedForcing OracleJump ArithmeticHierarchy IdealInterpretation IdealLocality
open PersistentRestrictions PersistentLocality PersistentPresentation PersistentCountability
noncomputable section

theorem nonpersistent_witness {J : CountableIdeal} {σ : J ≃o J}
    (h : ¬ Persistent J σ) :
    ∃ x, ∀ (K : CountableIdeal) (hJK : J.carrier ⊆ K.carrier) (τ : K ≃o K),
      x ∈ K.carrier → ¬ Extends hJK σ τ := by
  simpa only [Persistent,not_forall,not_exists,not_and] using h

theorem source_4_1_10 (I J : CountableIdeal) (ρ : I ≃o I)
    (hp : Persistent I ρ) (hz : degree (jump FixedArithmetic.zero) ∈ I.carrier)
    (hIJ : I.carrier ⊆ J.carrier) (hj : JumpClosed (ideal J)) :
    ∃ σ : J ≃o J, Extends hIJ ρ σ ∧ Persistent J σ := by
  classical
  by_contra hn
  have hnot (σ : J ≃o J) (he : Extends hIJ ρ σ) : ¬ Persistent J σ :=
    fun hpσ => hn ⟨σ,he,hpσ⟩
  obtain ⟨H,hpres⟩ := presentation_exists J
  let S : Set (J ≃o J) := {σ | RecursivePred (iterate H 11) (Graph σ hpres)}
  have hS : S.Countable := arithmetic_maps_countable hpres _
  have : Countable S := hS.to_subtype
  have hwitness (σ : S) : ∃ x, Extends hIJ ρ σ.val →
      ∀ (K : CountableIdeal) (hJK : J.carrier ⊆ K.carrier) (τ : K ≃o K),
        x ∈ K.carrier → ¬ Extends hJK σ.val τ := by
    by_cases he : Extends hIJ ρ σ.val
    · obtain ⟨x,hx⟩ := nonpersistent_witness (hnot σ.val he)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨⊥,fun h => (he h).elim⟩
  choose w hw using hwitness
  let L := JumpIdeal.generated (degree H)
  have hJL : J.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨n,rfl⟩ := (hpres x).mp hx
    exact L.lower (CodingExtraction.column_projection_reduces H n) (JumpIdeal.includes _)
  obtain ⟨b,hb⟩ := CountableBound.countable_bounded (Set.range w ∪ L.carrier)
    ((Set.countable_range w).union L.countable)
  obtain ⟨K,hIK,τ,hbK,he⟩ := hp b
  have hLK : L.carrier ⊆ K.carrier := fun x hx => K.lower (hb x (Or.inr hx)) hbK
  have hJK : J.carrier ⊆ K.carrier := fun x hx => hLK (hJL hx)
  obtain ⟨σ,hρ,hτ,hr⟩ := PersistentRestrictionCode.restriction ρ τ hIK he hz
    hIJ hJK hj hpres hLK
  let s : S := ⟨σ,hr⟩
  have hwK : w s ∈ K.carrier := K.lower (hb (w s) (Or.inl ⟨s,rfl⟩)) hbK
  exact hw s hρ K hJK τ hwK hτ

end
end TuringRigidity.PersistentExtension

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_ArithmeticJumpBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.UniformArithmetic
open ArithmeticHierarchy OracleJump UniformOracle
noncomputable section

theorem form_mono {Y n s P} (h : Form Y n s P) {m : ℕ} (hnm : n ≤ m) :
    Form Y m s P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact h
  | succ k ih => exact ih.raise

theorem Arith.normal_form {P} (h : Arith P) :
    ∃ k, ∀ O Y, (∀ i, Reduces (O i) Y) → Sigma Y k (P O) := by
  induction h with
  | pure P hP =>
    refine ⟨0,fun O Y _ => ?_⟩
    classical
    exact _root_.OAI.TuringRigidity.UniformOracle.total_primrec (Primrec.ite hP (Primrec.const 1) (Primrec.const 0))
  | query i =>
    refine ⟨0,fun O Y h => ?_⟩
    have hh := RecursiveIn.iff_nat.mp (h i)
    exact hh.of_eq (fun v => by simp [oracleFunction])
  | neg h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,fun O Y h => (hk O Y h).neg.switch⟩
  | and h g ih ig =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := ig
    exact ⟨max k l,fun O Y h =>
      (form_mono (hk O Y h) (le_max_left _ _)).and
        (form_mono (hl O Y h) (le_max_right _ _))⟩
  | ex h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,fun O Y h => (hk O Y h).raise.ex⟩
  | comp f h hf ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k,fun O Y h => (hk O Y h).comp hf⟩

theorem Arith.jump_bound {P} (h : Arith P) :
    ∃ k, ∀ O Y, (∀ i, Reduces (O i) Y) → RecursivePred (iterate Y k) (P O) := by
  obtain ⟨k,hk⟩ := h.normal_form
  exact ⟨k,fun O Y hY => form_recursive (hk O Y hY)⟩

end
end TuringRigidity.UniformArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Computability_JumpIdealPresentation
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.JumpIdealPresentation
open Encodable EncodedForcing OracleJump ArithmeticHierarchy IndexMatrix TableIndices
open PersistentRestrictions PersistentPresentation UniformArithmetic
noncomputable section

theorem graph_sigma (Y : Oracle) (e : ℕ) : Sigma Y 1 (tableGraph Y e) := by
  classical
  have hr := IndexMatrix.run_uniform_recursive Y
  have hf := UniformOracle.total_comp hr (UniformOracle.total_primrec
    (Primrec₂.natPair.comp (Primrec.const e)
      (Primrec₂.natPair.comp UniformArithmetic.left_primrec UniformArithmetic.right_primrec)))
  have hcheck : Primrec (fun q : ℕ => if q = encode (some (1 : ℕ)) then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const 1) (Primrec.const 0)
  have h : RecursivePred Y (fun v => run Y (machine e) (Nat.unpair v).1 (Nat.unpair v).2 = some 1) := by
    exact (UniformOracle.total_comp (UniformOracle.total_primrec hcheck) hf).of_eq
      (fun v => by simp only [Nat.unpair_pair,Encodable.encode_injective.eq_iff,UniformArithmetic.left,UniformArithmetic.right]; split <;> simp_all)
  exact (exists_form (n := 0) h).congr
    (fun _ => by simp only [Nat.unpair_pair,tableGraph])

theorem tableOracle_reduces_jump (Y : Oracle) (e : ℕ) :
    Reduces (tableOracle Y e) (jump Y) := by
  apply RecursiveIn.iff_nat.mpr
  exact (form_recursive (graph_sigma Y e)).of_eq
    (fun v => by
      classical
      simp [oracleFunction,tableOracle])

theorem presents (X : Oracle) : Presented (JumpIdeal.generated (degree X)) (presentation X) := by
  intro x
  constructor
  · rintro ⟨n,hn⟩
    have hx : x ≤ degree (iterate X n) := by simpa only [GlobalLocality.degreeIterate_degree] using hn
    obtain ⟨A,rfl⟩ := degree_surjective x
    obtain ⟨d,hd⟩ := reduces_represents hx
    have hd' : Represents (iterate X n) (machine (encode d)) A := by simpa using hd
    refine ⟨Nat.pair n (encode d),?_⟩
    rw [presentation_column,tableOracle_eq hd']
  · rintro ⟨k,rfl⟩
    obtain ⟨⟨n,e⟩,rfl⟩ := Nat.pairEquiv.surjective k
    change degree (columns (presentation X) (Nat.pair n e)) ∈ _
    rw [presentation_column]
    refine ⟨n+1,?_⟩
    simpa only [GlobalLocality.degreeIterate_degree,iterate,degree_le_iff] using tableOracle_reduces_jump (iterate X n) e

theorem presentation_arith : Arith (fun O v =>
    tableOracle (columns (O 0) (Nat.unpair (Nat.unpair v).1).1)
      (Nat.unpair (Nat.unpair v).1).2 (Nat.unpair v).2 = true) := by
  have hB := column_arith (parameter_arith 0) UniformArithmetic.left_primrec
  have h := tableOracle_arith hB UniformArithmetic.right_primrec
  exact h

theorem presentation_bounded (X : Oracle) :
    ∃ k, Reduces (presentation X) (iterate (omegaJump X) k) := by
  obtain ⟨k,hk⟩ := presentation_arith.jump_bound
  refine ⟨k,RecursiveIn.iff_nat.mpr ?_⟩
  have h := hk (fun _ => omegaJump X) (omegaJump X) (fun _ => reduces_refl _)
  exact h.of_eq (fun v => by
    simp only [omegaJump_column]
    by_cases value : presentation X v = true
    · simp [oracleFunction,presentation] at value ⊢
      simp [value]
    · simp [oracleFunction,presentation] at value ⊢
      simp [value])

end
end TuringRigidity.JumpIdealPresentation

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Constructibility_PersistenceRealClosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.PersistenceRealClosure
open EncodedForcing OracleJump ArithmeticHierarchy UniformArithmetic JumpIdealPresentation
open PersistentRestrictions PersistentPresentation PersistentCountability NumericalIdeal
open NumericalAutomorphism NumericalExtension
noncomputable section

theorem Closed.jump {M : Set Oracle} (hM : Closed M) {A : Oracle} (hA : A ∈ M) : jump A ∈ M := by
  have h := hM.lower (hM.omega hA) (CodingExtraction.column_projection_reduces (omegaJump A) 1)
  change columns (omegaJump A) 1 ∈ M at h
  simpa only [omegaJump_column,OracleJump.iterate] using h

theorem Closed.iterate {M : Set Oracle} (hM : Closed M) {A : Oracle} (hA : A ∈ M) (n : ℕ) :
    OracleJump.iterate A n ∈ M := by
  induction n with
  | zero => exact hA
  | succ n ih => exact hM.jump ih

theorem Closed.presentation {M : Set Oracle} (hM : Closed M) {A : Oracle} (hA : A ∈ M) :
    JumpIdealPresentation.presentation A ∈ M := by
  obtain ⟨k,hk⟩ := presentation_bounded A
  exact hM.lower (hM.iterate (hM.omega hA) k) hk

end
end TuringRigidity.PersistenceRealClosure

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetPresentationDecoding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetPresentationDecoding
open BoundedSetTheory TransitiveNameModel
universe u

theorem class_mem (M : ZFSet.{u}) (hM : Transitive M) (hS : Separation M)
    {d E x : ZFSet.{u}} (hd : d ∈ M) (hE : E ∈ M) (hx : x ∈ M) :
    classSet d E x ∈ M := by
  let e := cons x (cons E (fun _ => d))
  have he : ∀ i, e i ∈ M := by intro i; cases i with
    | zero => exact hx
    | succ i => cases i <;> simp [e,hd,hE]
  simpa only [Formula.eval_pairMem,e,cons_zero,cons_succ,classSet] using
    sep_mem M hM hS (.pairMem 1 0 2) e he hd

theorem quotient_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hPow : PowerSet M) (hS : Separation M)
    {d E a : ZFSet.{u}} (hd : d ∈ M) (hE : E ∈ M) (ha : a ∈ M) :
    quotientSet d E a ∈ M := by
  obtain ⟨p,hp,hpdef⟩ := internal_power M hM hPow hd
  let e := cons a (cons d (fun _ => E))
  have he : ∀ i, e i ∈ M := by intro i; cases i with
    | zero => exact ha
    | succ i => cases i <;> simp [e,hd,hE]
  let φ : Formula := .existsMem 1 (classFormula 1 0 3 4)
  have h := sep_mem M hM hS φ e he hp
  have eq : ZFSet.sep (fun c => φ.Eval (cons c e)) p = quotientSet d E a := by
    apply ZFSet.ext
    intro c
    simp only [ZFSet.mem_sep,φ,Formula.Eval,eval_classFormula,cons_zero,cons_succ,e,
      mem_quotientSet]
    constructor
    · exact And.right
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(hpdef _).mpr ⟨class_mem M hM hS hd hE (hM a ha x hx),?_⟩,⟨x,hx,rfl⟩⟩
      intro y hy
      exact (mem_classSet _ _ _ _).mp hy |>.1
  exact eq ▸ h

end TuringRigidity.SetPresentationDecoding

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelReals
attribute [-instance] _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableCertificate _root_.OAI.TuringRigidity.CertificateMatrix.instDecidableReads _root_.OAI.TuringRigidity.IndexMatrix.instDecidableValidMatrix _root_.OAI.TuringRigidity.OrderNormalForm.instDecidableOrderMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelReals
open BoundedSetTheory TransitiveNameModel SetPresentationDecoding
universe u
noncomputable section

theorem realSet_subset (A : Oracle) : realSet.{u} A ⊆ ZFSet.omega :=
  fun _ h => (ZFSet.mem_sep.mp h).1

theorem realSet_injective : Function.Injective realSet.{u} := by
  intro A B he
  funext n
  have h : A n = true ↔ B n = true := by rw [← nat_mem_realSet,he,nat_mem_realSet]
  cases ha : A n <;> cases hb : B n <;> simp_all

theorem realSet_oracleOf {x : ZFSet.{u}} (hx : x ⊆ ZFSet.omega) :
    realSet (oracleOf x) = x := by
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    obtain ⟨n,rfl⟩ := (mem_omega y).mp (realSet_subset _ hy)
    simpa [oracleOf] using (nat_mem_realSet _ n).mp hy
  · intro hy
    obtain ⟨n,rfl⟩ := (mem_omega y).mp (hx hy)
    apply (nat_mem_realSet _ _).mpr
    simpa [oracleOf] using hy

theorem internal_reals (M : ZFSet.{u}) (hM : Transitive M)
    (hPow : PowerSet M) (hS : Separation M) (hI : Infinity M) :
    ∃ r ∈ M, ∀ x, x ∈ r ↔ ∃ A ∈ reals M, x = realSet A := by
  obtain ⟨r,hr,hrdef⟩ := internal_power M hM hPow (omega_mem M hM hS hI)
  refine ⟨r,hr,fun x => ?_⟩
  rw [hrdef]
  constructor
  · rintro ⟨hxM,hx⟩
    exact ⟨oracleOf x,by simpa only [reals,Set.mem_ofPred_eq,realSet_oracleOf hx] using hxM,
      (realSet_oracleOf hx).symm⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨hA,realSet_subset A⟩

theorem omega_exists (P : ZFSet.{u} → Prop) :
    (∃ x ∈ ZFSet.omega, P x) ↔ ∃ n, P (natSet n) := by
  constructor
  · rintro ⟨x,hx,hP⟩
    obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
    exact ⟨n,hP⟩
  · rintro ⟨n,hP⟩
    exact ⟨_,(mem_omega _).mpr ⟨n,rfl⟩,hP⟩

theorem real_comprehension (M : ZFSet.{u}) (hM : Transitive M)
    (hS : Separation M) (hI : Infinity M)
    (A : Oracle) (φ : Formula) (e : ℕ → ZFSet.{u}) (he : ∀ i, e i ∈ M)
    (hφ : ∀ n, φ.Eval (cons (natSet n) e) ↔ A n = true) : A ∈ reals M := by
  have h := sep_mem M hM hS φ e he (omega_mem M hM hS hI)
  have eq : ZFSet.sep (fun x => φ.Eval (cons x e)) ZFSet.omega = realSet A := by
    apply ZFSet.ext
    intro x
    by_cases hx : x ∈ ZFSet.omega
    · obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
      simp only [ZFSet.mem_sep,hx,true_and,nat_mem_realSet,hφ]
    · simp only [ZFSet.mem_sep,hx,false_and]
      exact iff_false_intro (fun h => hx (realSet_subset A h)) |>.symm
  change realSet A ∈ M
  exact eq ▸ h

end
end TuringRigidity.SetModelReals

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetDegreeDecoding
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetDegreeDecoding
open BoundedSetTheory TransitiveNameModel SetPresentationDecoding SetModelReals
open PersistentRestrictions PersistentPresentation
universe u
noncomputable section

@[simp] theorem real_mem_degreeSet (A : Oracle) (a : Degree) :
    realSet.{u} A ∈ degreeSet a ↔ degree A = a := by
  simp only [degreeSet,ZFSet.mem_sep,ZFSet.mem_powerset,oracleOf_realSet]
  exact and_iff_right (realSet_subset A)

theorem mem_degreeSet (a : Degree) (x : ZFSet.{u}) :
    x ∈ degreeSet a ↔ ∃ A, x = realSet A ∧ degree A = a := by
  constructor
  · intro hx
    obtain ⟨hs,he⟩ := ZFSet.mem_sep.mp hx
    exact ⟨oracleOf x,(realSet_oracleOf (ZFSet.mem_powerset.mp hs)).symm,he⟩
  · rintro ⟨A,rfl,he⟩
    exact (real_mem_degreeSet A a).mpr he

theorem degreeSet_injective : Function.Injective degreeSet.{u} := by
  intro a b he
  obtain ⟨A,rfl⟩ := degree_surjective a
  exact (real_mem_degreeSet A b).mp (he ▸ (real_mem_degreeSet A (degree A)).mpr rfl)

theorem class_eq_degreeSet (M : ZFSet.{u})
    (hLower : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    {d E : ZFSet.{u}} (hd : ∀ x, x ∈ d ↔ ∃ A ∈ reals M, x = realSet A)
    (hE : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ E ↔ degree A = degree B)
    {A : Oracle} (hA : A ∈ reals M) :
    classSet d E (realSet A) = degreeSet (degree A) := by
  apply ZFSet.ext
  intro x
  rw [mem_classSet,mem_degreeSet]
  constructor
  · rintro ⟨hx,hAx⟩
    obtain ⟨B,hB,rfl⟩ := (hd x).mp hx
    exact ⟨B,rfl,((hE A hA B hB).mp hAx).symm⟩
  · rintro ⟨B,rfl,hBA⟩
    have hB : B ∈ reals M := hLower hA ((degree_eq_iff B A).mp hBA).1
    exact ⟨(hd _).mpr ⟨B,hB,rfl⟩,(hE A hA B hB).mpr hBA.symm⟩

theorem quotient_eq_idealSet (M : ZFSet.{u})
    (hLower : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    {d E a : ZFSet.{u}} (hd : ∀ x, x ∈ d ↔ ∃ A ∈ reals M, x = realSet A)
    (hE : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ E ↔ degree A = degree B)
    {I : CountableIdeal} {A : Oracle} (hA : Presented I A)
    (ha : ∀ x, x ∈ a ↔ ∃ n, x = realSet (EncodedForcing.columns A n))
    (hcols : ∀ n, EncodedForcing.columns A n ∈ reals M) :
    quotientSet d E a = idealSet I := by
  apply ZFSet.ext
  intro x
  rw [mem_quotientSet,mem_idealSet]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨n,rfl⟩ := (ha y).mp hy
    refine ⟨degree (EncodedForcing.columns A n),(hA _).mpr ⟨n,rfl⟩,?_⟩
    exact hxy.trans (class_eq_degreeSet M hLower hd hE (hcols n))
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨n,hn⟩ := (hA b).mp hb
    refine ⟨realSet (EncodedForcing.columns A n),(ha _).mpr ⟨n,rfl⟩,?_⟩
    rw [class_eq_degreeSet M hLower hd hE (hcols n),hn]

end
end TuringRigidity.SetDegreeDecoding

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelIteration
open BoundedSetTheory TransitiveNameModel SetModelReals
universe u
noncomputable section

theorem finiteGraph_zero (f : ℕ → ZFSet.{u}) : finiteGraph 0 f = ∅ := by
  apply ZFSet.ext
  intro z
  simp only [mem_finiteGraph,Nat.not_lt_zero,false_and,exists_false,ZFSet.notMem_empty]

theorem finiteGraph_succ (n : ℕ) (f : ℕ → ZFSet.{u}) :
    finiteGraph (n+1) f = insert (ZFSet.pair (natSet n) (f n)) (finiteGraph n f) := by
  apply ZFSet.ext
  intro z
  simp only [mem_finiteGraph,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact Or.inr ⟨i,hi,he⟩
    · exact Or.inl he
  · rintro (he|⟨i,hi,he⟩)
    · exact ⟨n,Nat.lt_succ_self n,he⟩
    · exact ⟨i,Nat.lt_succ_of_lt hi,he⟩

theorem finiteGraph_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hω : ZFSet.omega.{u} ∈ M)
    (n : ℕ) (f : ℕ → ZFSet.{u}) (hf : ∀ i < n, f i ∈ M) : finiteGraph n f ∈ M := by
  induction n with
  | zero =>
    rw [finiteGraph_zero]
    exact hM _ hω _ ZFSet.omega_zero
  | succ n ih =>
    rw [finiteGraph_succ]
    have hn := hM _ hω _ ((mem_omega _).mpr ⟨n,rfl⟩)
    have hp := orderedPair_mem M hM hP hn (hf n (Nat.lt_succ_self n))
    have hs := singleton_mem M hM hP hp
    have hu := binary_union_mem M hM hP hU hs (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)))
    have he : ({ZFSet.pair (natSet n) (f n)} : ZFSet.{u}) ∪ finiteGraph n f =
        insert (ZFSet.pair (natSet n) (f n)) (finiteGraph n f) := by
      apply ZFSet.ext
      intro z
      simp only [ZFSet.mem_union,ZFSet.mem_singleton,ZFSet.mem_insert_iff]
    exact he ▸ hu

theorem eval_traceFormula (n x y p v g w z : ℕ) (e : ℕ → ZFSet.{u})
    (k : ℕ) (hn : e n = natSet k) (hw : e w = ZFSet.omega) (hz : e z = natSet 0) :
    (traceFormula n x y p v g w z).Eval e ↔ Trace (e v) (e g) k (e x) (e y) (e p) := by
  simp only [traceFormula,Formula.Eval,Formula.eval_pairMem,Formula.eval_allMem,
    Formula.eval_imp,Formula.eval_successor,cons_zero,cons_succ,hn,hw,hz,Trace]
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  constructor
  · intro h i hi a ha hp
    obtain ⟨s,_,hs,b,hb,hpb,hgb⟩ := h (natSet i) ((natSet_mem_natSet i k).mpr hi) a ha hp
    exact ⟨b,hb,by simpa only [hs,natSet] using hpb,hgb⟩
  · intro h i hi a ha hp
    obtain ⟨j,hj,rfl⟩ := (mem_natSet k i).mp hi
    obtain ⟨b,hb,hpb,hgb⟩ := h j hj a ha hp
    exact ⟨natSet (j+1),(mem_omega _).mpr ⟨j+1,rfl⟩,rfl,b,hb,hpb,hgb⟩

theorem iterate_mem {v : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ v, F x ∈ v) {x : ZFSet.{u}} (hx : x ∈ v) (n : ℕ) : F^[n] x ∈ v := by
  induction n with
  | zero => exact hx
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hF _ ih

theorem trace_correct {v g : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ v, F x ∈ v)
    (hg : ∀ x ∈ v, ∀ y ∈ v, ZFSet.pair x y ∈ g ↔ y = F x)
    {n : ℕ} {x y p : ZFSet.{u}} (hx : x ∈ v) (ht : Trace v g n x y p) : y = F^[n] x := by
  have hp (i : ℕ) (hi : i ≤ n) : ZFSet.pair (natSet i) (F^[i] x) ∈ p := by
    induction i with
    | zero => exact ht.1
    | succ i ih =>
      have hv := iterate_mem F hF hx i
      obtain ⟨b,hb,hpb,hgb⟩ := ht.2.1 i (by omega) _ hv (ih (by omega))
      have he := (hg _ hv b hb).mp hgb
      simpa only [he,Function.iterate_succ_apply'] using hpb
  exact (ht.2.2 _ (iterate_mem F hF hx n) (hp n le_rfl)).symm

theorem finiteGraph_trace {v g : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ v, F x ∈ v)
    (hg : ∀ x ∈ v, ∀ y ∈ v, ZFSet.pair x y ∈ g ↔ y = F x)
    {x : ZFSet.{u}} (hx : x ∈ v) (n : ℕ) :
    Trace v g n x (F^[n] x) (finiteGraph (n+1) (fun i => F^[i] x)) := by
  refine ⟨(pair_mem_finiteGraph _ _ _ _).mpr ⟨by omega,rfl⟩,?_,?_⟩
  · intro i hi a ha hpa
    have he := ((pair_mem_finiteGraph _ _ _ _).mp hpa).2
    subst a
    refine ⟨F^[i+1] x,iterate_mem F hF hx (i+1),
      (pair_mem_finiteGraph _ _ _ _).mpr ⟨by omega,rfl⟩,?_⟩
    apply (hg _ (iterate_mem F hF hx i) _ (iterate_mem F hF hx (i+1))).mpr
    exact Function.iterate_succ_apply' F i x
  · intro b _ hpb
    exact ((pair_mem_finiteGraph _ _ _ _).mp hpb).2

end
end TuringRigidity.SetModelIteration

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelRecursion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelIteration
open BoundedSetTheory TransitiveNameModel SetModelReals
universe u
noncomputable section

theorem mem_iterationSet {v : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ v, F x ∈ v) (z : ZFSet.{u}) :
    z ∈ iterationSet v F ↔ ∃ n : ℕ, ∃ x ∈ v,
      z = ZFSet.pair (ZFSet.pair (natSet n) x) (F^[n] x) := by
  rw [iterationSet,ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨n,x,hx,rfl⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨(mem_omega _).mpr ⟨n,rfl⟩,hx⟩,iterate_mem F hF hx n⟩,⟨n,x,hx,rfl⟩⟩

theorem eval_iterationFormula (z v g p d : ZFSet.{u}) :
    iterationFormula.Eval (cons z (cons ZFSet.omega (cons v (cons g
      (cons p (cons (natSet 0) (fun _ => d))))))) ↔
    ∃ n : ℕ, ∃ x ∈ v, ∃ y ∈ v, ∃ t ∈ d, ∃ s ∈ p,
      z = ZFSet.pair t y ∧ t = ZFSet.pair (natSet n) x ∧ Trace v g n x y s := by
  simp only [iterationFormula,Formula.Eval,cons_zero,cons_succ]
  rw [omega_exists]
  apply exists_congr
  intro n
  apply exists_congr
  intro x
  apply and_congr Iff.rfl
  apply exists_congr
  intro y
  apply and_congr Iff.rfl
  apply exists_congr
  intro t
  apply and_congr Iff.rfl
  apply exists_congr
  intro s
  apply and_congr Iff.rfl
  simp only [Formula.eval_orderedPair,cons_zero,cons_succ]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact eval_traceFormula _ _ _ _ _ _ _ _ _ n rfl rfl rfl

theorem iterationSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    {v g : ZFSet.{u}} (hv : v ∈ M) (hgM : g ∈ M)
    (F : ZFSet.{u} → ZFSet.{u}) (hF : ∀ x ∈ v, F x ∈ v)
    (hg : ∀ x ∈ v, ∀ y ∈ v, ZFSet.pair x y ∈ g ↔ y = F x) :
    iterationSet v F ∈ M := by
  have hω := omega_mem M hM hS hI
  have h0 : natSet.{u} 0 ∈ M := hM _ hω _ ((mem_omega _).mpr ⟨0,rfl⟩)
  let d := ZFSet.prod ZFSet.omega v
  have hd : d ∈ M := product_mem M hM hP hU hPow hS hω hv
  obtain ⟨p,hp,hpdef⟩ := internal_power M hM hPow hd
  have hprod := product_mem M hM hP hU hPow hS hd hv
  let e := cons ZFSet.omega (cons v (cons g (cons p (cons (natSet 0) (fun _ => d)))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hv
    · exact hgM
    · exact hp
    · exact h0
    · exact hd
  have hs := sep_mem M hM hS iterationFormula e he hprod
  have eq : ZFSet.sep (fun z => iterationFormula.Eval (cons z e)) (ZFSet.prod d v) =
      iterationSet v F := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,mem_iterationSet F hF,
      show iterationFormula.Eval (cons z e) ↔ _ from eval_iterationFormula z v g p d]
    constructor
    · rintro ⟨_,n,x,hx,y,hy,t,ht,s,hs,hz,htx,htrace⟩
      exact ⟨n,x,hx,by rw [hz,htx,trace_correct F hF hg hx htrace]⟩
    · rintro ⟨n,x,hx,rfl⟩
      let s := finiteGraph (n+1) (fun i => F^[i] x)
      have hsM : s ∈ M := finiteGraph_mem M hM hP hU hω _ _
        (fun i _ => hM v hv _ (iterate_mem F hF hx i))
      have hsD : s ⊆ d := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := (mem_finiteGraph _ _ _).mp hz
        exact ZFSet.pair_mem_prod.mpr ⟨(mem_omega _).mpr ⟨i,rfl⟩,iterate_mem F hF hx i⟩
      have hsP := (hpdef s).mpr ⟨hsM,hsD⟩
      have htD : ZFSet.pair (natSet n) x ∈ d :=
        ZFSet.pair_mem_prod.mpr ⟨(mem_omega _).mpr ⟨n,rfl⟩,hx⟩
      refine ⟨ZFSet.pair_mem_prod.mpr ⟨htD,iterate_mem F hF hx n⟩,
        n,x,hx,_,iterate_mem F hF hx n,_,htD,s,hsP,rfl,rfl,?_⟩
      exact finiteGraph_trace F hF hg hx n
  exact eq ▸ hs

end
end TuringRigidity.SetModelIteration

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelAddition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
universe u
noncomputable section

theorem setSucc_nat (n : ℕ) : setSucc (natSet.{u} n) = natSet (n+1) := rfl

theorem setSucc_omega : ∀ x ∈ ZFSet.omega.{u}, setSucc x ∈ ZFSet.omega := by
  intro x hx
  obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
  exact (mem_omega _).mpr ⟨n+1,rfl⟩

theorem pair_mem_successorSet {x y : ZFSet.{u}} (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    ZFSet.pair x y ∈ successorSet ↔ y = setSucc x := by
  simp only [successorSet,ZFSet.mem_sep,ZFSet.pair_mem_prod,hx,hy,true_and,ZFSet.pair_inj]
  constructor
  · rintro ⟨a,ha,he,hs⟩
    exact he ▸ hs
  · intro h
    exact ⟨x,hx,rfl,h⟩

theorem successorSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : successorSet.{u} ∈ M := by
  have hω := omega_mem M hM hS hI
  have hprod := product_mem M hM hP hU hPow hS hω hω
  have hs := sep_mem M hM hS successorFormula (fun _ => ZFSet.omega) (fun _ => hω) hprod
  have eq : ZFSet.sep (fun z => successorFormula.Eval (cons z (fun _ => ZFSet.omega)))
      (ZFSet.prod ZFSet.omega ZFSet.omega) = successorSet.{u} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,successorFormula,Formula.Eval,Formula.eval_orderedPair,
      Formula.eval_successor,cons_zero,cons_succ,successorSet]
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨x,hx,y,hy,hz,rfl⟩
      exact ⟨x,hx,hz⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,setSucc x,setSucc_omega x hx,rfl,rfl⟩
  exact eq ▸ hs

theorem iterate_setSucc (n m : ℕ) : setSucc^[n] (natSet.{u} m) = natSet (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change natSet (m+n+1) = natSet (m+(n+1))
    rw [Nat.add_assoc]

theorem addition_code (n m k : ℕ) :
    ZFSet.pair (ZFSet.pair (natSet.{u} n) (natSet m)) (natSet k) ∈ additionSet ↔ k = n+m := by
  rw [additionSet,mem_iterationSet setSucc setSucc_omega]
  constructor
  · rintro ⟨i,x,hx,he⟩
    obtain ⟨hinput,hout⟩ := ZFSet.pair_inj.mp he
    obtain ⟨hi,rfl⟩ := ZFSet.pair_inj.mp hinput
    have hin := natSet_injective hi
    rw [←hin,iterate_setSucc] at hout
    exact (natSet_injective hout).trans (Nat.add_comm m n)
  · intro hk
    refine ⟨n,natSet m,(mem_omega _).mpr ⟨m,rfl⟩,?_⟩
    rw [iterate_setSucc,hk,Nat.add_comm m n]

theorem additionSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : additionSet.{u} ∈ M :=
  iterationSet_mem M hM hP hU hPow hS hI (omega_mem M hM hS hI)
    (successorSet_mem M hM hP hU hPow hS hI) setSucc setSucc_omega
    (fun _ hx _ hy => pair_mem_successorSet hx hy)

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelMultiplicationStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
universe u
noncomputable section

theorem numberPair_injective : Function.Injective numberPair.{u} := by
  intro a b h
  obtain ⟨hl,hr⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (natSet_injective hl) (natSet_injective hr)

theorem mem_pairNumbers (x : ZFSet.{u}) : x ∈ pairNumbers ↔ ∃ q, x = numberPair q := by
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.mp hx
    obtain ⟨n,rfl⟩ := (mem_omega a).mp ha
    obtain ⟨m,rfl⟩ := (mem_omega b).mp hb
    exact ⟨(n,m),rfl⟩
  · rintro ⟨q,rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨(mem_omega _).mpr ⟨q.1,rfl⟩,(mem_omega _).mpr ⟨q.2,rfl⟩⟩

@[simp] theorem addStep_numberPair (n m : ℕ) :
    addStep (numberPair.{u} (n,m)) = numberPair (n,n+m) := by
  have h := Function.leftInverse_invFun numberPair_injective (n,m)
  change Function.invFun numberPair.{u} (numberPair (n,m)) = (n,m) at h
  simp only [addStep,h]

theorem addStep_closed : ∀ x ∈ pairNumbers.{u}, addStep x ∈ pairNumbers := by
  intro x hx
  obtain ⟨⟨n,m⟩,rfl⟩ := (mem_pairNumbers x).mp hx
  rw [addStep_numberPair]
  exact (mem_pairNumbers _).mpr ⟨(n,n+m),rfl⟩

theorem pair_mem_addStepSet {x y : ZFSet.{u}} (hx : x ∈ pairNumbers) (hy : y ∈ pairNumbers) :
    ZFSet.pair x y ∈ addStepSet ↔ y = addStep x := by
  simp only [addStepSet,ZFSet.mem_sep,ZFSet.pair_mem_prod,hx,hy,true_and,ZFSet.pair_inj]
  constructor
  · rintro ⟨a,ha,he,hs⟩
    exact he ▸ hs
  · intro h
    exact ⟨x,hx,rfl,h⟩

theorem eval_addStepFormula (z : ZFSet.{u}) :
    addStepFormula.Eval (cons z (cons ZFSet.omega (cons pairNumbers (fun _ => additionSet)))) ↔
      ∃ x ∈ pairNumbers, z = ZFSet.pair x (addStep x) := by
  simp only [addStepFormula,Formula.Eval,Formula.eval_orderedPair,Formula.eval_pairMem,
    cons_zero,cons_succ]
  constructor
  · rintro ⟨n,hn,m,hm,k,hk,x,hx,y,hy,hz,hxnm,hynk,hadd⟩
    obtain ⟨i,rfl⟩ := (mem_omega n).mp hn
    obtain ⟨j,rfl⟩ := (mem_omega m).mp hm
    obtain ⟨l,rfl⟩ := (mem_omega k).mp hk
    rw [hxnm] at hadd
    have hl := (addition_code i j l).mp hadd
    refine ⟨x,hx,?_⟩
    rw [hz,hxnm,hynk,hl]
    exact congrArg (ZFSet.pair (numberPair (i,j))) (addStep_numberPair i j).symm
  · rintro ⟨x,hx,hz⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (mem_pairNumbers x).mp hx
    have hy : numberPair.{u} (i,i+j) ∈ pairNumbers := (mem_pairNumbers _).mpr ⟨_,rfl⟩
    refine ⟨natSet i,(mem_omega _).mpr ⟨i,rfl⟩,natSet j,(mem_omega _).mpr ⟨j,rfl⟩,
      natSet (i+j),(mem_omega _).mpr ⟨i+j,rfl⟩,numberPair (i,j),hx,numberPair (i,i+j),hy,
      ?_,rfl,rfl,(addition_code i j (i+j)).mpr rfl⟩
    simpa only [addStep_numberPair] using hz

theorem addStepSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : addStepSet.{u} ∈ M := by
  have hω := omega_mem M hM hS hI
  have hp : pairNumbers.{u} ∈ M := product_mem M hM hP hU hPow hS hω hω
  have ha := additionSet_mem M hM hP hU hPow hS hI
  have hprod := product_mem M hM hP hU hPow hS hp hp
  let e := cons ZFSet.omega (cons pairNumbers (fun _ => additionSet))
  have he : ∀ i, e i ∈ M := by intro i; rcases i with _|_|i <;> simp [e,hω,hp,ha]
  have hs := sep_mem M hM hS addStepFormula e he hprod
  have eq : ZFSet.sep (fun z => addStepFormula.Eval (cons z e)) (ZFSet.prod pairNumbers pairNumbers) =
      addStepSet.{u} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,show ∀ z, addStepFormula.Eval (cons z e) ↔ _ from eval_addStepFormula,
      addStepSet]
  exact eq ▸ hs

theorem iterate_addStep (n m : ℕ) :
    addStep^[n] (numberPair.{u} (m,0)) = numberPair (m,n*m) := by
  induction n with
  | zero => simp only [Function.iterate_zero,Function.id_def,Nat.zero_mul]
  | succ n ih => rw [Function.iterate_succ_apply',ih,addStep_numberPair,Nat.succ_mul,Nat.add_comm]

theorem multiplicationIteration_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : multiplicationIteration.{u} ∈ M := by
  have hω := omega_mem M hM hS hI
  exact iterationSet_mem M hM hP hU hPow hS hI
    (product_mem M hM hP hU hPow hS hω hω)
    (addStepSet_mem M hM hP hU hPow hS hI) addStep addStep_closed
    (fun _ hx _ hy => pair_mem_addStepSet hx hy)

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelMultiplication
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
universe u
noncomputable section

theorem eval_mulFormula (n m k i d D z : ℕ) (e : ℕ → ZFSet.{u}) (a b c : ℕ)
    (hn : e n = natSet a) (hm : e m = natSet b) (hk : e k = natSet c)
    (hi : e i = multiplicationIteration) (hd : e d = pairNumbers)
    (hD : e D = ZFSet.prod ZFSet.omega pairNumbers) (hz : e z = natSet 0) :
    (mulFormula n m k i d D z).Eval e ↔ c = a*b := by
  simp only [mulFormula,Formula.Eval,Formula.eval_orderedPair,Formula.eval_pairMem,
    cons_zero,cons_succ,hn,hm,hk,hi,hd,hD,hz]
  constructor
  · rintro ⟨s,hs,t,ht,w,hw,hsb,htbc,hwas,hwt⟩
    change ZFSet.pair w t ∈ iterationSet pairNumbers addStep at hwt
    obtain ⟨q,x,hx,he⟩ := (mem_iterationSet addStep addStep_closed _).mp hwt
    obtain ⟨hleft,hright⟩ := ZFSet.pair_inj.mp he
    rw [hwas] at hleft
    obtain ⟨hqa,hxs⟩ := ZFSet.pair_inj.mp hleft
    have hq := natSet_injective hqa
    rw [←hxs,hsb,←hq] at hright
    change t = addStep^[a] (numberPair (b,0)) at hright
    rw [iterate_addStep,htbc] at hright
    exact natSet_injective (ZFSet.pair_inj.mp hright).2
  · intro hc
    have hs : numberPair.{u} (b,0) ∈ pairNumbers := (mem_pairNumbers _).mpr ⟨_,rfl⟩
    have ht : numberPair.{u} (b,c) ∈ pairNumbers := (mem_pairNumbers _).mpr ⟨_,rfl⟩
    have hw : ZFSet.pair (natSet a) (numberPair.{u} (b,0)) ∈ ZFSet.prod ZFSet.omega pairNumbers :=
      ZFSet.pair_mem_prod.mpr ⟨(mem_omega _).mpr ⟨a,rfl⟩,hs⟩
    refine ⟨numberPair (b,0),hs,numberPair (b,c),ht,_,hw,rfl,rfl,rfl,?_⟩
    exact (mem_iterationSet addStep addStep_closed _).mpr
      ⟨a,numberPair (b,0),hs,by rw [iterate_addStep,hc]⟩

theorem multiplication_code (n m k : ℕ) :
    ZFSet.pair (numberPair.{u} (n,m)) (natSet k) ∈ multiplicationSet ↔ k = n*m := by
  simp only [multiplicationSet,ZFSet.mem_sep,ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨_,a,b,he⟩
    obtain ⟨hin,hout⟩ := ZFSet.pair_inj.mp he
    have hab := numberPair_injective hin
    have hn : n = a := congrArg Prod.fst hab
    have hm : m = b := congrArg Prod.snd hab
    simpa only [←hn,←hm] using natSet_injective hout
  · intro hk
    exact ⟨⟨(mem_pairNumbers _).mpr ⟨_,rfl⟩,(mem_omega _).mpr ⟨k,rfl⟩⟩,
      n,m,by rw [hk]⟩

theorem multiplicationSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : multiplicationSet.{u} ∈ M := by
  have hω := omega_mem M hM hS hI
  have h0 : natSet.{u} 0 ∈ M := hM _ hω _ ((mem_omega _).mpr ⟨0,rfl⟩)
  have hd : pairNumbers.{u} ∈ M := product_mem M hM hP hU hPow hS hω hω
  have hD := product_mem M hM hP hU hPow hS hω hd
  have hi := multiplicationIteration_mem M hM hP hU hPow hS hI
  have hprod := product_mem M hM hP hU hPow hS hd hω
  let e := cons ZFSet.omega (cons pairNumbers (cons multiplicationIteration
    (cons (ZFSet.prod ZFSet.omega pairNumbers) (fun _ => natSet 0))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hd
    · exact hi
    · exact hD
    · exact h0
  have hs := sep_mem M hM hS multiplicationFormula e he hprod
  have hφ (z : ZFSet.{u}) : multiplicationFormula.Eval (cons z e) ↔
      ∃ n m, z = ZFSet.pair (numberPair (n,m)) (natSet (n*m)) := by
    simp only [multiplicationFormula,Formula.Eval,Formula.eval_orderedPair,
      cons_zero,cons_succ,e]
    constructor
    · rintro ⟨n,hn,m,hm,k,hk,t,ht,hz,htnm,hmu⟩
      obtain ⟨a,rfl⟩ := (mem_omega n).mp hn
      obtain ⟨b,rfl⟩ := (mem_omega m).mp hm
      obtain ⟨c,rfl⟩ := (mem_omega k).mp hk
      have hc := (eval_mulFormula 3 2 1 7 6 8 9
        (cons t (cons (natSet c) (cons (natSet b) (cons (natSet a) (cons z e)))))
        a b c rfl rfl rfl rfl rfl rfl rfl).mp hmu
      exact ⟨a,b,by simpa only [htnm,hc,numberPair] using hz⟩
    · rintro ⟨n,m,rfl⟩
      refine ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,natSet m,(mem_omega _).mpr ⟨m,rfl⟩,
        natSet (n*m),(mem_omega _).mpr ⟨n*m,rfl⟩,numberPair (n,m),
        (mem_pairNumbers _).mpr ⟨_,rfl⟩,rfl,rfl,?_⟩
      exact (eval_mulFormula 3 2 1 7 6 8 9
        (cons (numberPair (n,m)) (cons (natSet (n*m)) (cons (natSet m) (cons (natSet n)
          (cons (ZFSet.pair (numberPair (n,m)) (natSet (n*m))) e)))))
        n m (n*m) rfl rfl rfl rfl rfl rfl rfl).mpr rfl
  have eq : ZFSet.sep (fun z => multiplicationFormula.Eval (cons z e))
      (ZFSet.prod pairNumbers ZFSet.omega) = multiplicationSet.{u} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,hφ,multiplicationSet]
  exact eq ▸ hs

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelSequences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSequences
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
universe u
noncomputable section

theorem eval_sliceFormula (z r a q d : ZFSet.{u}) :
    sliceFormula.Eval (cons z (cons ZFSet.omega (cons r (cons a (cons q (fun _ => d)))))) ↔
    ∃ n : ℕ, ∃ b ∈ r, ∃ t ∈ d,
      z = ZFSet.pair (natSet n) b ∧ t = ZFSet.pair (natSet n) a ∧ ZFSet.pair t b ∈ q := by
  simp only [sliceFormula,Formula.Eval,Formula.eval_orderedPair,Formula.eval_pairMem,
    cons_zero,cons_succ]
  rw [omega_exists]

theorem sequence_mem_of_iteration (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    {r : ZFSet.{u}} (hr : r ∈ M) (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ r, F x ∈ r) (hq : iterationSet r F ∈ M)
    {A : Oracle} (hA : realSet A ∈ r) (B : ℕ → Oracle)
    (hB : ∀ n, F^[n] (realSet A) = realSet (B n)) : sequenceSet B ∈ M := by
  have hω := omega_mem M hM hS hI
  let d := ZFSet.prod ZFSet.omega r
  have hd : d ∈ M := product_mem M hM hP hU hPow hS hω hr
  have ha := hM r hr _ hA
  let e := cons ZFSet.omega (cons r (cons (realSet A) (cons (iterationSet r F) (fun _ => d))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hr
    · exact ha
    · exact hq
    · exact hd
  have hs := sep_mem M hM hS sliceFormula e he hd
  have eq : ZFSet.sep (fun z => sliceFormula.Eval (cons z e)) d = sequenceSet B := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,mem_sequenceSet,
      show sliceFormula.Eval (cons z e) ↔ _ from eval_sliceFormula z r (realSet A) (iterationSet r F) d]
    constructor
    · rintro ⟨_,n,b,hb,t,ht,hz,htA,hqt⟩
      obtain ⟨m,x,hx,hpair⟩ := (mem_iterationSet F hF _).mp hqt
      obtain ⟨hfirst,hsecond⟩ := ZFSet.pair_inj.mp hpair
      rw [htA] at hfirst
      obtain ⟨hn,hxA⟩ := ZFSet.pair_inj.mp hfirst
      have hnm := natSet_injective hn
      refine ⟨n,?_⟩
      rw [hz,hsecond,←hxA,←hnm,hB]
    · rintro ⟨n,rfl⟩
      have hb : realSet (B n) ∈ r := hB n ▸ iterate_mem F hF hA n
      have hn : natSet.{u} n ∈ ZFSet.omega := (mem_omega _).mpr ⟨n,rfl⟩
      refine ⟨ZFSet.pair_mem_prod.mpr ⟨hn,hb⟩,n,_,hb,_,
        ZFSet.pair_mem_prod.mpr ⟨hn,hA⟩,rfl,rfl,?_⟩
      exact (mem_iterationSet F hF _).mpr ⟨n,realSet A,hA,by rw [hB]⟩
  exact eq ▸ hs

theorem eval_flattenFormula (m : ℕ) (r q p d : ZFSet.{u}) :
    flattenFormula.Eval (cons (natSet m) (cons ZFSet.omega
      (cons r (cons q (cons p (fun _ => d)))))) ↔
    ∃ n k : ℕ, ∃ t ∈ d, ∃ b ∈ r,
      t = ZFSet.pair (natSet n) (natSet k) ∧ ZFSet.pair t (natSet m) ∈ p ∧
      ZFSet.pair (natSet n) b ∈ q ∧ natSet k ∈ b := by
  simp only [flattenFormula,Formula.Eval,Formula.eval_orderedPair,Formula.eval_pairMem,
    cons_zero,cons_succ]
  rw [omega_exists]
  apply exists_congr
  intro n
  rw [omega_exists]

theorem flatten_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    {r p : ZFSet.{u}} (hr : r ∈ M)
    (hrdef : ∀ x, x ∈ r ↔ ∃ A ∈ reals M, x = realSet A)
    (hp : p ∈ M) (hpdef : PairingCode p) (F : ℕ → Oracle)
    (hF : ∀ n, F n ∈ reals M) (hq : sequenceSet F ∈ M) :
    (fun v => F (Nat.unpair v).1 (Nat.unpair v).2) ∈ reals M := by
  have hω := omega_mem M hM hS hI
  let d := ZFSet.prod ZFSet.omega ZFSet.omega
  have hd : d ∈ M := product_mem M hM hP hU hPow hS hω hω
  let e := cons ZFSet.omega (cons r (cons (sequenceSet F) (cons p (fun _ => d))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hr
    · exact hq
    · exact hp
    · exact hd
  apply real_comprehension M hM hS hI _ flattenFormula e he
  intro m
  rw [show flattenFormula.Eval (cons (natSet m) e) ↔ _ from eval_flattenFormula m r (sequenceSet F) p d]
  constructor
  · rintro ⟨n,k,t,ht,b,hb,htnk,hpm,hqb,hkb⟩
    rw [htnk] at hpm
    have hm := (hpdef n k m).mp hpm
    have hbF := (pair_mem_sequenceSet F n b).mp hqb
    rw [hbF] at hkb
    simpa only [hm,Nat.unpair_pair] using (nat_mem_realSet _ _).mp hkb
  · intro hm
    let n := (Nat.unpair m).1
    let k := (Nat.unpair m).2
    have hn : natSet.{u} n ∈ ZFSet.omega := (mem_omega _).mpr ⟨n,rfl⟩
    have hk : natSet.{u} k ∈ ZFSet.omega := (mem_omega _).mpr ⟨k,rfl⟩
    refine ⟨n,k,_,ZFSet.pair_mem_prod.mpr ⟨hn,hk⟩,_,
      (hrdef _).mpr ⟨F n,hF n,rfl⟩,rfl,?_,(pair_mem_sequenceSet F n _).mpr rfl,?_⟩
    · exact (hpdef n k m).mpr (Nat.pair_unpair m).symm
    · exact (nat_mem_realSet _ _).mpr hm

end
end TuringRigidity.SetModelSequences

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration SetModelSequences
universe u
noncomputable section

@[simp] theorem natPair_mem (n m : ℕ) :
    ZFSet.pair (natSet.{u} n) (natSet m) ∈ pairNumbers :=
  (mem_pairNumbers _).mpr ⟨(n,m),rfl⟩

theorem multiplication_code' (n m k : ℕ) :
    ZFSet.pair (ZFSet.pair (natSet.{u} n) (natSet m)) (natSet k) ∈ multiplicationSet ↔ k = n*m :=
  multiplication_code n m k

theorem eval_pairFormula (n m k a b d w : ℕ) (e : ℕ → ZFSet.{u}) (i j l : ℕ)
    (hn : e n = natSet i) (hm : e m = natSet j) (hk : e k = natSet l)
    (ha : e a = additionSet) (hb : e b = multiplicationSet)
    (hd : e d = pairNumbers) (hw : e w = ZFSet.omega) :
    (pairFormula n m k a b d w).Eval e ↔ l = Nat.pair i j := by
  simp only [pairFormula,Formula.eval_disj,Formula.Eval,eval_tripleFormula,
    cons_zero,cons_succ,hn,hm,hk,ha,hb,hd,hw,natSet_mem_natSet]
  simp_rw [omega_exists]
  simp only [natPair_mem,true_and,addition_code,multiplication_code']
  by_cases h : i < j <;> simp [h,Nat.pair]

theorem pairingSet_code : PairingCode pairingSet.{u} := by
  intro n m k
  simp only [pairingSet,ZFSet.mem_sep,ZFSet.pair_mem_prod,natPair_mem,true_and]
  constructor
  · rintro ⟨_,a,b,he⟩
    obtain ⟨hin,hout⟩ := ZFSet.pair_inj.mp he
    have hab : (n,m) = (a,b) := numberPair_injective hin
    have hn : n = a := congrArg Prod.fst hab
    have hm : m = b := congrArg Prod.snd hab
    simpa only [←hn,←hm] using natSet_injective hout
  · intro hk
    exact ⟨(mem_omega _).mpr ⟨k,rfl⟩,n,m,by simp only [hk,numberPair]⟩

theorem pairingSet_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M) : pairingSet.{u} ∈ M := by
  have hω := omega_mem M hM hS hI
  have hd : pairNumbers.{u} ∈ M := product_mem M hM hP hU hPow hS hω hω
  have ha := additionSet_mem M hM hP hU hPow hS hI
  have hb := multiplicationSet_mem M hM hP hU hPow hS hI
  have hprod := product_mem M hM hP hU hPow hS hd hω
  let e := cons ZFSet.omega (cons pairNumbers (cons additionSet (fun _ => multiplicationSet)))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hd
    · exact ha
    · exact hb
  have hs := sep_mem M hM hS pairingFormula e he hprod
  have hφ (z : ZFSet.{u}) : pairingFormula.Eval (cons z e) ↔
      ∃ n m, z = ZFSet.pair (numberPair (n,m)) (natSet (Nat.pair n m)) := by
    simp only [pairingFormula,Formula.Eval,Formula.eval_orderedPair,
      cons_zero,cons_succ,e]
    constructor
    · rintro ⟨n,hn,m,hm,k,hk,t,ht,hz,htnm,hpr⟩
      obtain ⟨a,rfl⟩ := (mem_omega n).mp hn
      obtain ⟨b,rfl⟩ := (mem_omega m).mp hm
      obtain ⟨c,rfl⟩ := (mem_omega k).mp hk
      have hc := (eval_pairFormula 3 2 1 7 8 6 5
        (cons t (cons (natSet c) (cons (natSet b) (cons (natSet a) (cons z e)))))
        a b c rfl rfl rfl rfl rfl rfl rfl).mp hpr
      exact ⟨a,b,by simpa only [htnm,hc,numberPair] using hz⟩
    · rintro ⟨n,m,rfl⟩
      refine ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,natSet m,(mem_omega _).mpr ⟨m,rfl⟩,
        natSet (Nat.pair n m),(mem_omega _).mpr ⟨Nat.pair n m,rfl⟩,numberPair (n,m),
        natPair_mem n m,rfl,rfl,?_⟩
      exact (eval_pairFormula 3 2 1 7 8 6 5
        (cons (numberPair (n,m)) (cons (natSet (Nat.pair n m)) (cons (natSet m) (cons (natSet n)
          (cons (ZFSet.pair (numberPair (n,m)) (natSet (Nat.pair n m))) e)))))
        n m (Nat.pair n m) rfl rfl rfl rfl rfl rfl rfl).mpr rfl
  have eq : ZFSet.sep (fun z => pairingFormula.Eval (cons z e))
      (ZFSet.prod pairNumbers ZFSet.omega) = pairingSet.{u} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,hφ,pairingSet]
  exact eq ▸ hs

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelFunctionGraphs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelFunctions
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration SetModelArithmetic
universe u
noncomputable section

variable {M : ZFSet.{u}} (C : Context M)
include C

theorem Context.omega_mem : ZFSet.omega.{u} ∈ M :=
  BoundedSetTheory.omega_mem M C.transitive C.separation C.infinity

theorem Context.nat_mem (n : ℕ) : natSet.{u} n ∈ M :=
  C.transitive _ C.omega_mem _ ((mem_omega _).mpr ⟨n,rfl⟩)

theorem Context.prod_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) :
    ZFSet.prod a b ∈ M :=
  product_mem M C.transitive C.pairing C.union C.power C.separation ha hb

theorem graph_of_formula (f : ℕ → ℕ) (p : Formula) (e : ℕ → ZFSet.{u})
    (he : ∀ i, e i ∈ M)
    (hp : ∀ n m, p.Eval (cons (ZFSet.pair (natSet n) (natSet m)) e) ↔ m = f n) :
    HasGraph M f := by
  refine ⟨ZFSet.sep (fun z => p.Eval (cons z e)) pairNumbers,
    sep_mem M C.transitive C.separation p e he (C.prod_mem C.omega_mem C.omega_mem),?_⟩
  intro n m
  simp only [ZFSet.mem_sep,natPair_mem,true_and,hp]

theorem graph_of_relation (f : ℕ → ℕ) (p : Formula) (e : ℕ → ZFSet.{u})
    (he : ∀ i, e i ∈ M)
    (hp : ∀ n m, p.Eval (cons (natSet m) (cons (natSet n) e)) ↔ m = f n) :
    HasGraph M f := by
  let r : ℕ → ℕ := fun i => if i < 2 then i else i+2
  let q : Formula := .existsMem 1 (.existsMem 2
    (.conj (.orderedPair 2 1 0) (p.rename r)))
  let d := cons ZFSet.omega e
  apply graph_of_formula C f q d
  · intro i
    cases i with
    | zero => exact C.omega_mem
    | succ i => exact he i
  · intro n m
    simp only [q,d,Formula.Eval,Formula.eval_orderedPair,Formula.eval_rename_comp,
      cons_zero,cons_succ]
    constructor
    · rintro ⟨x,hx,y,hy,hz,hp'⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hz
      have hh : cons (natSet m) (cons (natSet n)
          (cons (ZFSet.pair (natSet n) (natSet m)) (cons ZFSet.omega e))) ∘ r =
          cons (natSet m) (cons (natSet n) e) := by
        funext i
        rcases i with _|_|i <;> simp [r,cons]
      rw [hh] at hp'
      exact (hp n m).mp hp'
    · intro h
      refine ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,natSet m,
        (mem_omega _).mpr ⟨m,rfl⟩,rfl,?_⟩
      have hh : cons (natSet m) (cons (natSet n)
          (cons (ZFSet.pair (natSet n) (natSet m)) (cons ZFSet.omega e))) ∘ r =
          cons (natSet m) (cons (natSet n) e) := by
        funext i
        rcases i with _|_|i <;> simp [r,cons]
      rw [hh]
      exact (hp n m).mpr h

theorem const_graph (k : ℕ) : HasGraph M (fun _ => k) := by
  apply graph_of_relation C _ (.equal 0 2) (fun _ => natSet k) (fun _ => C.nat_mem k)
  intro n m
  exact ⟨fun h => natSet_injective h,fun h => congrArg natSet h⟩

theorem id_graph : HasGraph M id := by
  apply graph_of_relation C _ (.equal 0 1) (fun _ => ZFSet.omega) (fun _ => C.omega_mem)
  intro n m
  exact ⟨fun h => natSet_injective h,fun h => congrArg natSet h⟩

theorem succ_graph : HasGraph M Nat.succ := by
  refine ⟨successorSet,successorSet_mem M C.transitive C.pairing C.union C.power
    C.separation C.infinity,?_⟩
  intro n m
  rw [pair_mem_successorSet ((mem_omega _).mpr ⟨n,rfl⟩)
    ((mem_omega _).mpr ⟨m,rfl⟩),setSucc_nat]
  exact ⟨fun h => natSet_injective h,fun h => congrArg natSet h⟩

theorem HasGraph.comp {f g : ℕ → ℕ} (hf : HasGraph M f) (hg : HasGraph M g) :
    HasGraph M (fun n => f (g n)) := by
  obtain ⟨a,ha,hac⟩ := hf
  obtain ⟨b,hb,hbc⟩ := hg
  let e := cons ZFSet.omega (cons a (fun _ => b))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [e,C.omega_mem,ha,hb]
  apply graph_of_relation C _ (.existsMem 2 (.conj (.pairMem 2 0 5) (.pairMem 0 1 4))) e he
  intro n m
  simp only [Formula.Eval,Formula.eval_pairMem,cons_zero,cons_succ,e]
  rw [omega_exists]
  simp only [hac,hbc]
  constructor
  · rintro ⟨k,rfl,h⟩
    exact h
  · intro h
    exact ⟨g n,rfl,h⟩

end
end TuringRigidity.SetModelFunctions

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelFunctionPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelFunctions
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration SetModelArithmetic
universe u
noncomputable section
variable {M : ZFSet.{u}} (C : Context M)
include C

theorem Context.pairing_mem : pairingSet.{u} ∈ M :=
  pairingSet_mem M C.transitive C.pairing C.union C.power C.separation C.infinity

theorem Context.pairNumbers_mem : pairNumbers.{u} ∈ M := C.prod_mem C.omega_mem C.omega_mem

omit C in
@[simp] theorem pairing_code (n m k : ℕ) :
    ZFSet.pair (ZFSet.pair (natSet.{u} n) (natSet m)) (natSet k) ∈ pairingSet ↔
      k = Nat.pair n m := pairingSet_code n m k

theorem left_graph : HasGraph M (fun n => (Nat.unpair n).1) := by
  let e := cons ZFSet.omega (cons pairNumbers (fun _ => pairingSet))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [e,C.omega_mem,C.pairNumbers_mem,C.pairing_mem]
  apply graph_of_relation C _ (.existsMem 2 (tripleFormula 1 0 2 5 4)) e he
  intro n m
  simp only [Formula.Eval,eval_tripleFormula,cons_zero,cons_succ,e]
  rw [omega_exists]
  simp only [natPair_mem,true_and,pairing_code]
  constructor
  · rintro ⟨k,rfl⟩
    simp
  · intro h
    exact ⟨(Nat.unpair n).2,by rw [h,Nat.pair_unpair]⟩

theorem right_graph : HasGraph M (fun n => (Nat.unpair n).2) := by
  let e := cons ZFSet.omega (cons pairNumbers (fun _ => pairingSet))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [e,C.omega_mem,C.pairNumbers_mem,C.pairing_mem]
  apply graph_of_relation C _ (.existsMem 2 (tripleFormula 0 1 2 5 4)) e he
  intro n m
  simp only [Formula.Eval,eval_tripleFormula,cons_zero,cons_succ,e]
  rw [omega_exists]
  simp only [natPair_mem,true_and,pairing_code]
  constructor
  · rintro ⟨k,rfl⟩
    simp
  · intro h
    exact ⟨(Nat.unpair n).1,by rw [h,Nat.pair_unpair]⟩

theorem HasGraph.pair {f g : ℕ → ℕ} (hf : HasGraph M f) (hg : HasGraph M g) :
    HasGraph M (fun n => Nat.pair (f n) (g n)) := by
  obtain ⟨a,ha,hac⟩ := hf
  obtain ⟨b,hb,hbc⟩ := hg
  let e := cons ZFSet.omega (cons a (cons b (cons pairNumbers (fun _ => pairingSet))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp [e,C.omega_mem,ha,hb,C.pairNumbers_mem,C.pairing_mem]
  apply graph_of_relation C _ (.existsMem 2 (.existsMem 3
    (.conj (.pairMem 3 1 5) (.conj (.pairMem 3 0 6) (tripleFormula 1 0 2 8 7))))) e he
  intro n m
  simp only [Formula.Eval,Formula.eval_pairMem,eval_tripleFormula,cons_zero,cons_succ,e]
  simp_rw [omega_exists]
  simp only [hac,hbc,natPair_mem,true_and,pairing_code]
  constructor
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨f n,g n,rfl,rfl,h⟩

end
end TuringRigidity.SetModelFunctions

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelFunctionIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelFunctions
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration SetModelArithmetic
universe u
noncomputable section
variable {M : ZFSet.{u}} (C : Context M)
include C

omit C in
theorem natLift_closed (f : ℕ → ℕ) : ∀ x ∈ ZFSet.omega.{u}, natLift f x ∈ ZFSet.omega := by
  intro x hx
  obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
  exact (mem_omega _).mpr ⟨f n,natLift_nat f n⟩

omit C in
theorem iterate_natLift (f : ℕ → ℕ) (n m : ℕ) :
    (natLift f)^[n] (natSet.{u} m) = natSet (f^[n] m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,natLift_nat,Function.iterate_succ_apply']

omit C in
theorem natIteration_code (f : ℕ → ℕ) (n m k : ℕ) :
    ZFSet.pair (ZFSet.pair (natSet.{u} n) (natSet m)) (natSet k) ∈ natIteration f ↔
      k = f^[n] m := by
  rw [natIteration,mem_iterationSet _ (natLift_closed f)]
  constructor
  · rintro ⟨i,x,hx,he⟩
    obtain ⟨hi,hk⟩ := ZFSet.pair_inj.mp he
    obtain ⟨hnum,rfl⟩ := ZFSet.pair_inj.mp hi
    have hin := natSet_injective hnum
    rw [←hin,iterate_natLift] at hk
    exact natSet_injective hk
  · intro h
    refine ⟨n,natSet m,(mem_omega _).mpr ⟨m,rfl⟩,?_⟩
    rw [iterate_natLift,h]

theorem natIteration_mem {f : ℕ → ℕ} (hf : HasGraph M f) : natIteration.{u} f ∈ M := by
  obtain ⟨g,hg,hgc⟩ := hf
  apply iterationSet_mem M C.transitive C.pairing C.union C.power C.separation C.infinity
    C.omega_mem hg (natLift f) (natLift_closed f)
  intro x hx y hy
  obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
  obtain ⟨m,rfl⟩ := (mem_omega y).mp hy
  rw [hgc,natLift_nat]
  exact ⟨fun h => congrArg natSet h,fun h => natSet_injective h⟩

theorem HasGraph.iterate {f : ℕ → ℕ} (hf : HasGraph M f) :
    HasGraph M (fun v => f^[(Nat.unpair v).2] (Nat.unpair v).1) := by
  let e := cons ZFSet.omega (cons pairNumbers (cons pairingSet (fun _ => natIteration f)))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|i <;>
      simp [e,C.omega_mem,C.pairNumbers_mem,C.pairing_mem,natIteration_mem C hf]
  apply graph_of_relation C _ (.existsMem 2 (.existsMem 3 (.existsMem 5
    (.conj (tripleFormula 2 1 4 7 6)
      (.conj (.orderedPair 0 1 2) (.pairMem 0 3 8)))))) e he
  intro n m
  simp only [Formula.Eval,eval_tripleFormula,Formula.eval_orderedPair,Formula.eval_pairMem,
    cons_zero,cons_succ,e]
  simp_rw [omega_exists]
  simp only [natPair_mem,true_and,pairing_code]
  constructor
  · rintro ⟨a,b,t,ht,hn,rfl,h⟩
    rw [natIteration_code] at h
    simpa only [hn,Nat.unpair_pair] using h
  · intro h
    refine ⟨(Nat.unpair n).1,(Nat.unpair n).2,
      ZFSet.pair (natSet (Nat.unpair n).2) (natSet (Nat.unpair n).1),
      natPair_mem _ _,(Nat.pair_unpair n).symm,rfl,?_⟩
    exact (natIteration_code _ _ _ _).mpr h

end
end TuringRigidity.SetModelFunctions

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelPrimrec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelFunctions
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration SetModelArithmetic
universe u
noncomputable section

variable {M : ZFSet.{u}}

theorem HasGraph.congr {f g : ℕ → ℕ} (hf : HasGraph M f) (h : ∀ n, f n = g n) :
    HasGraph M g := (funext h) ▸ hf

theorem iterate_recStep (f g : ℕ → ℕ) (z n : ℕ) :
    (recStep g)^[n] (recStart f z) = Nat.pair z (Nat.pair n (recValue f g z n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [recStep,Nat.unpair_pair,recValue]

theorem HasGraph.prec (C : Context M) {f g : ℕ → ℕ}
    (hf : HasGraph M f) (hg : HasGraph M g) :
    HasGraph M (Nat.unpaired (recValue f g)) := by
  have hs : HasGraph M (recStep g) :=
    HasGraph.pair C (left_graph C) (HasGraph.pair C
      (HasGraph.comp C (succ_graph C) (HasGraph.comp C (left_graph C) (right_graph C))) hg)
  have hz : HasGraph M (recStart f) :=
    HasGraph.pair C (id_graph C) (HasGraph.pair C (const_graph C 0) hf)
  have hp := HasGraph.pair C (HasGraph.comp C hz (left_graph C)) (right_graph C)
  have hi := HasGraph.comp C (HasGraph.iterate C hs) hp
  have h := HasGraph.comp C (HasGraph.comp C (right_graph C) (right_graph C)) hi
  apply h.congr
  intro v
  simp only [Nat.unpair_pair,iterate_recStep,Nat.unpaired]

theorem natPrimrec_graph (C : Context M) {f : ℕ → ℕ} (hf : Nat.Primrec f) : HasGraph M f := by
  induction hf with
  | zero => exact const_graph C 0
  | succ => exact succ_graph C
  | left => exact left_graph C
  | right => exact right_graph C
  | pair hf hg ihf ihg => exact HasGraph.pair C ihf ihg
  | comp hf hg ihf ihg => exact HasGraph.comp C ihf ihg
  | prec hf hg ihf ihg => exact HasGraph.prec C ihf ihg

theorem primrec_graph (C : Context M) {f : ℕ → ℕ} (hf : Primrec f) : HasGraph M f :=
  natPrimrec_graph C (Primrec.nat_iff.mp hf)

end
end TuringRigidity.SetModelFunctions

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_Syntax_BoundedDefinability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.BoundedDefinability
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelFunctions
universe u
noncomputable section

theorem parity_ext {α : Sort*} {f g : ℕ → α} (he : ∀ n, f (2*n) = g (2*n))
    (ho : ∀ n, f (2*n+1) = g (2*n+1)) : f = g := by
  funext n
  have hm : n%2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n%2=0
  · have hn : n=2*(n/2) := by omega
    rw [hn]
    exact he _
  · have hn : n=2*(n/2)+1 := by omega
    rw [hn]
    exact ho _

@[simp] theorem mix_slotMap (e d : ℕ → ZFSet.{u}) (r s : ℕ → ℕ) :
    mix e d ∘ slotMap r s = mix (e ∘ r) (d ∘ s) := by
  apply parity_ext <;> intro n <;> simp

variable {M : ZFSet.{u}} {P Q : (ℕ → ZFSet.{u}) → Prop}

theorem Definable.congr (h : Definable M P) (he : ∀ e, P e ↔ Q e) : Definable M Q := by
  obtain ⟨p,d,hd,hp⟩ := h
  exact ⟨p,d,hd,fun e => (hp e).trans (he e)⟩

theorem Definable.subst (h : Definable M P) (r : ℕ → ℕ) :
    Definable M (fun e => P (e ∘ r)) := by
  obtain ⟨p,d,hd,hp⟩ := h
  refine ⟨p.rename (slotMap r id),d,hd,?_⟩
  intro e
  simpa only [Formula.eval_rename_comp,mix_slotMap,Function.comp_id] using hp (e ∘ r)

theorem Definable.neg (h : Definable M P) : Definable M (fun e => ¬ P e) := by
  obtain ⟨p,d,hd,hp⟩ := h
  exact ⟨.neg p,d,hd,fun e => not_congr (hp e)⟩

theorem Definable.and (hP : Definable M P) (hQ : Definable M Q) :
    Definable M (fun e => P e ∧ Q e) := by
  obtain ⟨p,d,hd,hp⟩ := hP
  obtain ⟨q,c,hc,hq⟩ := hQ
  refine ⟨.conj (p.rename (slotMap id (fun i => 2*i)))
    (q.rename (slotMap id (fun i => 2*i+1))),mix d c,?_,?_⟩
  · intro i
    unfold mix
    split <;> first | exact hd _ | exact hc _
  · intro e
    simp only [Formula.Eval,Formula.eval_rename_comp,mix_slotMap,Function.comp_id]
    have hd' : mix d c ∘ (fun i => 2*i) = d := by funext i; simp
    have hc' : mix d c ∘ (fun i => 2*i+1) = c := by funext i; simp
    rw [hd',hc',hp,hq]

theorem bind_mix (x : ZFSet.{u}) (e d : ℕ → ZFSet.{u}) :
    cons x (mix e d) ∘ bindSlots = mix (cons x e) d := by
  apply parity_ext
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp
  · intro n
    simp [show 2*n+2 = (2*n+1)+1 from by omega]

theorem Definable.existsParam (h : Definable M P) {a : ZFSet.{u}} (ha : a ∈ M) :
    Definable M (fun e => ∃ x ∈ a, P (cons x e)) := by
  obtain ⟨p,d,hd,hp⟩ := h
  let r := slotMap id Nat.succ
  refine ⟨.existsMem 1 ((p.rename r).rename bindSlots),cons a d,?_,?_⟩
  · intro i
    cases i with
    | zero => exact ha
    | succ i => exact hd i
  · intro e
    have hd' : cons a d ∘ Nat.succ = d := rfl
    simp only [r,Formula.Eval,Formula.eval_rename_comp,bind_mix,mix_slotMap,Function.comp_id,hd',hp,
      show mix e (cons a d) 1 = a from rfl]

theorem member_definable (C : Context M) (i j : ℕ) : Definable M (fun e => e i ∈ e j) :=
  ⟨.member (2*i) (2*j),fun _ => ZFSet.omega,fun _ => C.omega_mem,fun e => by simp [Formula.Eval]⟩

theorem equal_param {a : ZFSet.{u}} (ha : a ∈ M) (i : ℕ) :
    Definable M (fun e => e i = a) :=
  ⟨.equal (2*i) 1,fun _ => a,fun _ => ha,fun e => by simp [Formula.Eval,mix]⟩

theorem pairMem_param {a : ZFSet.{u}} (ha : a ∈ M) (i j : ℕ) :
    Definable M (fun e => ZFSet.pair (e i) (e j) ∈ a) :=
  ⟨.pairMem (2*i) (2*j) 1,fun _ => a,fun _ => ha,fun e => by simp [mix]⟩

theorem Definable.sep_mem (C : Context M) (h : Definable M P) (e : ℕ → ZFSet.{u})
    (he : ∀ i, e i ∈ M) {a : ZFSet.{u}} (ha : a ∈ M) :
    ZFSet.sep (fun x => P (cons x e)) a ∈ M := by
  obtain ⟨p,d,hd,hp⟩ := h
  let q := p.rename bindSlots
  have hm : ∀ i, mix e d i ∈ M := by
    intro i
    unfold mix
    split <;> first | exact he _ | exact hd _
  have hs := BoundedSetTheory.sep_mem M C.transitive C.separation q (mix e d) hm ha
  have hh : ZFSet.sep (fun x => q.Eval (cons x (mix e d))) a =
      ZFSet.sep (fun x => P (cons x e)) a := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep,q,Formula.eval_rename_comp,bind_mix,hp]
  exact hh ▸ hs

end
end TuringRigidity.BoundedDefinability

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelArithmeticSyntax
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSyntax
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelArithmetic SetModelFunctions
open BoundedDefinability UniformArithmetic Encodable
universe u
noncomputable section

variable {M : ZFSet.{u}}

theorem pairCode_definable (C : Context M) (i j k : ℕ) :
    Definable M (fun e => PairCode (e i) (e j) (e k)) := by
  refine ⟨tripleFormula (2*i) (2*j) (2*k) 1 3,
    cons pairingSet (fun _ => pairNumbers),?_,?_⟩
  · intro n
    cases n with
    | zero => exact C.pairing_mem
    | succ n => exact C.pairNumbers_mem
  · intro e
    simp only [eval_tripleFormula,mix_even,PairCode]
    rfl

@[simp] theorem pairCode_nat (i j k : ℕ) :
    PairCode (natSet.{u} i) (natSet j) (natSet k) ↔ k = Nat.pair i j := by
  simp only [PairCode,natPair_mem,true_and,pairing_code]

theorem pure_definition (C : Context M) (P : ℕ → Prop) (hP : PrimrecPred P) :
    ArithmeticDefinition M (fun _ n => P n) := by
  obtain ⟨d,hd⟩ := hP
  let : DecidablePred P := d
  obtain ⟨g,hg,hgc⟩ := primrec_graph C (Primrec.encode.comp hd)
  let Q := fun e : ℕ → ZFSet.{u} => ∃ x ∈ ZFSet.omega,
    x = natSet 1 ∧ ZFSet.pair (e 0) x ∈ g
  have hQ : Definable M Q :=
    ((equal_param (C.nat_mem 1) 0).and (pairMem_param hg 1 0)).existsParam C.omega_mem
  refine ⟨Q,hQ,?_⟩
  intro e n hn
  simp only [Q,hn,omega_exists]
  constructor
  · rintro ⟨k,hk,hgk⟩
    have hk' : k=1 := natSet_injective hk
    have hh := (hgc n k).mp hgk
    rw [hk'] at hh
    by_contra h
    simp [h] at hh
  · intro h
    exact ⟨1,rfl,(hgc n 1).mpr (by simp [h])⟩

theorem query_definition (C : Context M) (i : ℕ) :
    ArithmeticDefinition M (fun O n => O i n = true) := by
  refine ⟨fun e => e 0 ∈ e (i+1),member_definable C 0 (i+1),?_⟩
  intro e n hn
  simp [hn,oracleOf]

theorem ArithmeticDefinition.neg {P : Predicate} (h : ArithmeticDefinition M P) :
    ArithmeticDefinition M (fun O n => ¬ P O n) := by
  obtain ⟨Q,hQ,hc⟩ := h
  exact ⟨fun e => ¬ Q e,hQ.neg,fun e n hn => not_congr (hc e n hn)⟩

theorem ArithmeticDefinition.and {P R : Predicate}
    (hP : ArithmeticDefinition M P) (hR : ArithmeticDefinition M R) :
    ArithmeticDefinition M (fun O n => P O n ∧ R O n) := by
  obtain ⟨Q,hQ,hc⟩ := hP
  obtain ⟨S,hS,hs⟩ := hR
  exact ⟨fun e => Q e ∧ S e,hQ.and hS,fun e n hn => and_congr (hc e n hn) (hs e n hn)⟩

theorem ArithmeticDefinition.comp (C : Context M) {P : Predicate}
    (h : ArithmeticDefinition M P) {f : ℕ → ℕ} (hf : Primrec f) :
    ArithmeticDefinition M (fun O n => P O (f n)) := by
  obtain ⟨Q,hQ,hc⟩ := h
  obtain ⟨g,hg,hgc⟩ := primrec_graph C hf
  let R := fun e : ℕ → ZFSet.{u} => ∃ x ∈ ZFSet.omega,
    ZFSet.pair (e 0) x ∈ g ∧ Q (cons x e ∘ skipInput 1)
  have hR : Definable M R :=
    ((pairMem_param hg 1 0).and (hQ.subst (skipInput 1))).existsParam C.omega_mem
  refine ⟨R,hR,?_⟩
  intro e n hn
  simp only [R,omega_exists,hn,hgc]
  constructor
  · rintro ⟨k,rfl,hk⟩
    exact (hc (cons (natSet (f n)) e ∘ skipInput 1) (f n) rfl).mp hk
  · intro hh
    exact ⟨f n,rfl,(hc (cons (natSet (f n)) e ∘ skipInput 1) (f n) rfl).mpr hh⟩

theorem ArithmeticDefinition.ex (C : Context M) {P : Predicate}
    (h : ArithmeticDefinition M P) :
    ArithmeticDefinition M (fun O n => ∃ k, P O (Nat.pair n k)) := by
  obtain ⟨Q,hQ,hc⟩ := h
  let R := fun e : ℕ → ZFSet.{u} => ∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega,
    PairCode (e 0) x y ∧ Q (cons y (cons x e) ∘ skipInput 2)
  have hR : Definable M R :=
    (((pairCode_definable C 2 1 0).and (hQ.subst (skipInput 2))).existsParam
      C.omega_mem).existsParam C.omega_mem
  refine ⟨R,hR,?_⟩
  intro e n hn
  simp only [R,hn]
  simp_rw [omega_exists]
  simp only [pairCode_nat]
  constructor
  · rintro ⟨k,l,rfl,hl⟩
    exact ⟨k,(hc (cons (natSet (Nat.pair n k)) (cons (natSet k) e) ∘ skipInput 2) (Nat.pair n k) rfl).mp hl⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,Nat.pair n k,rfl,(hc (cons (natSet (Nat.pair n k)) (cons (natSet k) e) ∘ skipInput 2) (Nat.pair n k) rfl).mpr hk⟩

theorem arith_definition (C : Context M) {P : Predicate} (h : Arith P) :
    ArithmeticDefinition M P := by
  induction h with
  | pure P hP => exact pure_definition C P hP
  | query i => exact query_definition C i
  | neg h ih => exact ih.neg
  | and h k ih ik => exact ih.and ik
  | ex h ih => exact ih.ex C
  | comp f h hf ih => exact ih.comp C hf

end
end TuringRigidity.SetModelSyntax

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelArithmeticClosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSyntax
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelArithmetic SetModelFunctions
open BoundedDefinability UniformArithmetic Encodable TableIndices IndexMatrix
universe u
noncomputable section

variable {M : ZFSet.{u}}

theorem arithmetic_comprehension (C : Context M) {P : Predicate} (hP : Arith P)
    (O : Oracles) (hO : ∀ i, O i ∈ reals M) (A : Oracle)
    (hA : ∀ n, P O n ↔ A n = true) : A ∈ reals M := by
  obtain ⟨Q,hQ,hc⟩ := arith_definition C hP
  let e : ℕ → ZFSet.{u} := fun i => realSet (O i)
  have he : ∀ i, e i ∈ M := hO
  have hs := hQ.sep_mem C e he C.omega_mem
  have hspec (n : ℕ) : Q (cons (natSet n) e) ↔ A n = true := by
    have hh := hc (cons (natSet n) e) n rfl
    have ho : (fun i => oracleOf (cons (natSet n) e (i+1))) = O := by
      funext i
      exact oracleOf_realSet (O i)
    rw [ho] at hh
    exact hh.trans (hA n)
  have eq : ZFSet.sep (fun x => Q (cons x e)) ZFSet.omega = realSet A := by
    apply ZFSet.ext
    intro x
    by_cases hx : x ∈ ZFSet.omega
    · obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
      simp only [ZFSet.mem_sep,hspec,nat_mem_realSet]
      exact and_iff_right ((mem_omega _).mpr ⟨n,rfl⟩)
    · constructor
      · intro h
        exact (hx (ZFSet.mem_sep.mp h).1).elim
      · intro h
        exact (hx (realSet_subset A h)).elim
  change realSet A ∈ M
  exact eq ▸ hs

theorem tableOracle_mem (C : Context M) {B : Oracle} (hB : B ∈ reals M) (e : ℕ) :
    tableOracle B e ∈ reals M := by
  have h : Arith (fun O v => tableGraph (O 0) e v) :=
    tableGraph_arith (parameter_arith 0) (Primrec.const 0) (Primrec.const e) Primrec.id
  apply arithmetic_comprehension C h (fun _ => B) (fun _ => hB) (tableOracle B e)
  intro n
  simp [tableOracle]

theorem lower_mem (C : Context M) {A B : Oracle} (hB : B ∈ reals M) (hAB : Reduces A B) :
    A ∈ reals M := by
  obtain ⟨c,hc⟩ := (reduces_iff_represents A B).mp hAB
  have hc' : Represents B (machine (encode c)) A := by simpa using hc
  rw [←tableOracle_eq hc']
  exact tableOracle_mem C hB (encode c)

theorem jump_mem (C : Context M) {A : Oracle} (hA : A ∈ reals M) :
    OracleJump.jump A ∈ reals M := by
  have h : Arith (fun O n => OracleJump.jump (O 0) n = true) :=
    query_at (jump_arith (parameter_arith 0)) (Primrec.const 0) Primrec.id
  exact arithmetic_comprehension C h (fun _ => A) (fun _ => hA) _ (fun _ => Iff.rfl)

end
end TuringRigidity.SetModelSyntax

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelJoin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
universe u
noncomputable section

theorem natSet_successor_eq (n m : ℕ) :
    natSet.{u} n = insert (natSet m) (natSet m) ↔ n = m+1 := by
  change natSet n = natSet (m+1) ↔ n = m+1
  exact natSet_injective.eq_iff

theorem join_true_iff (A B : Oracle) (v : ℕ) : join A B v = true ↔
    ∃ n, (v = 2*n ∧ A n = true) ∨ (v = 2*n+1 ∧ B n = true) := by
  constructor
  · intro h
    have hv : v = 2*(v/2) ∨ v = 2*(v/2)+1 := by omega
    refine ⟨v/2,?_⟩
    rcases hv with he|he
    · exact Or.inl ⟨he,(join_even A B (v/2)).symm.trans ((congrArg (join A B) he).symm.trans h)⟩
    · exact Or.inr ⟨he,(join_odd A B (v/2)).symm.trans ((congrArg (join A B) he).symm.trans h)⟩
  · rintro ⟨n,⟨rfl,hA⟩|⟨rfl,hB⟩⟩
    · exact (join_even A B n).trans hA
    · exact (join_odd A B n).trans hB

theorem eval_joinFormula (A B : Oracle) (v : ℕ) :
    joinFormula.Eval (cons (natSet.{u} v) (cons ZFSet.omega (cons (realSet A)
      (cons (realSet B) (cons additionSet (fun _ => pairNumbers)))))) ↔ join A B v = true := by
  simp only [joinFormula,Formula.Eval,Formula.eval_disj,eval_tripleFormula,
    Formula.eval_successor,cons_zero,cons_succ]
  simp_rw [omega_exists]
  simp only [natPair_mem,true_and,addition_code,natSet_successor_eq,nat_mem_realSet]
  rw [join_true_iff]
  simp [two_mul]

theorem join_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    {A B : Oracle} (hA : A ∈ reals M) (hB : B ∈ reals M) : join A B ∈ reals M := by
  have hω := omega_mem M hM hS hI
  have hd : pairNumbers.{u} ∈ M := product_mem M hM hP hU hPow hS hω hω
  have ha := additionSet_mem M hM hP hU hPow hS hI
  let e := cons ZFSet.omega (cons (realSet A) (cons (realSet B)
    (cons additionSet (fun _ => pairNumbers))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hA
    · exact hB
    · exact ha
    · exact hd
  exact real_comprehension M hM hS hI (join A B) joinFormula e he (eval_joinFormula A B)

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelColumns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelColumns
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelSequences
open EncodedForcing
universe u
noncomputable section

theorem eval_columnFormula (n b a p w d : ℕ) (e : ℕ → ZFSet.{u})
    (k : ℕ) (A B : Oracle) (hn : e n = natSet k) (hb : e b = realSet B)
    (ha : e a = realSet A) (hw : e w = ZFSet.omega)
    (hd : e d = ZFSet.prod ZFSet.omega ZFSet.omega) (hp : PairingCode (e p)) :
    (columnFormula n b a p w d).Eval e ↔ B = columns A k := by
  simp only [columnFormula,Formula.eval_allMem,Formula.eval_imp,Formula.Eval,
    Formula.eval_orderedPair,Formula.eval_pairMem,Formula.eval_iff,cons_zero,cons_succ,
    hn,hb,ha,hw,hd]
  constructor
  · intro h
    funext i
    have hi : natSet.{u} i ∈ ZFSet.omega := (mem_omega _).mpr ⟨i,rfl⟩
    have hm : natSet.{u} (Nat.pair k i) ∈ ZFSet.omega := (mem_omega _).mpr ⟨_,rfl⟩
    have hk : natSet.{u} k ∈ ZFSet.omega := (mem_omega _).mpr ⟨k,rfl⟩
    have hbit := h _ hi _ hm _ (ZFSet.pair_mem_prod.mpr ⟨hk,hi⟩)
      ⟨rfl,(hp k i (Nat.pair k i)).mpr rfl⟩
    simp only [nat_mem_realSet] at hbit
    change B i = A (Nat.pair k i)
    cases hbi : B i <;> cases hai : A (Nat.pair k i) <;> simp_all
  · intro h i hi m hm t ht hcond
    obtain ⟨j,rfl⟩ := (mem_omega i).mp hi
    obtain ⟨l,rfl⟩ := (mem_omega m).mp hm
    obtain ⟨rfl,hpkl⟩ := hcond
    have hl := (hp k j l).mp hpkl
    simp only [nat_mem_realSet,h,columns,hl]

theorem columns_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    (hL : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    {p : ZFSet.{u}} (hp : p ∈ M) (hpdef : PairingCode p)
    {A : Oracle} (hA : A ∈ reals M) : sequenceSet (columns A) ∈ M := by
  obtain ⟨r,hr,hrdef⟩ := internal_reals M hM hPow hS hI
  have hω := omega_mem M hM hS hI
  let d := ZFSet.prod ZFSet.omega ZFSet.omega
  have hd : d ∈ M := product_mem M hM hP hU hPow hS hω hω
  have hprod := product_mem M hM hP hU hPow hS hω hr
  let e := cons ZFSet.omega (cons r (cons (realSet A) (cons p (fun _ => d))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp only [e,cons_zero,cons_succ]
    · exact hω
    · exact hr
    · exact hA
    · exact hp
    · exact hd
  have hs := sep_mem M hM hS columnsFormula e he hprod
  have hφ (z : ZFSet.{u}) : columnsFormula.Eval (cons z e) ↔
      ∃ n, z = ZFSet.pair (natSet n) (realSet (columns A n)) := by
    simp only [columnsFormula,Formula.Eval,Formula.eval_orderedPair,cons_zero,cons_succ,e]
    rw [omega_exists]
    constructor
    · rintro ⟨n,b,hb,hz,hcol⟩
      obtain ⟨B,hB,rfl⟩ := (hrdef b).mp hb
      have heq := (eval_columnFormula 1 0 5 6 3 7 (cons (realSet B) (cons (natSet n) (cons z e))) n A B rfl rfl rfl rfl rfl hpdef).mp hcol
      exact ⟨n,by simpa only [heq] using hz⟩
    · rintro ⟨n,rfl⟩
      have hcn := hL hA (CodingExtraction.column_projection_reduces A n)
      refine ⟨n,realSet (columns A n),(hrdef _).mpr ⟨_,hcn,rfl⟩,rfl,?_⟩
      exact (eval_columnFormula 1 0 5 6 3 7 (cons (realSet (columns A n)) (cons (natSet n)
        (cons (ZFSet.pair (natSet n) (realSet (columns A n))) e))) n A (columns A n) rfl rfl rfl rfl rfl hpdef).mpr rfl
  have eq : ZFSet.sep (fun z => columnsFormula.Eval (cons z e)) (ZFSet.prod ZFSet.omega r) =
      sequenceSet (columns A) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,hφ,mem_sequenceSet]
    constructor
    · exact And.right
    · rintro ⟨n,rfl⟩
      have hcn := hL hA (CodingExtraction.column_projection_reduces A n)
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨(mem_omega _).mpr ⟨n,rfl⟩,
        (hrdef _).mpr ⟨_,hcn,rfl⟩⟩,⟨n,rfl⟩⟩
  exact eq ▸ hs

theorem columnRange_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hPow : PowerSet M) (hS : Separation M) (hI : Infinity M)
    {A : Oracle} (hcols : ∀ n, columns A n ∈ reals M)
    (hseq : sequenceSet (columns A) ∈ M) : columnRange A ∈ M := by
  obtain ⟨r,hr,hrdef⟩ := internal_reals M hM hPow hS hI
  have hω := omega_mem M hM hS hI
  let e := cons ZFSet.omega (fun _ => sequenceSet (columns A))
  have he : ∀ i, e i ∈ M := by intro i; cases i <;> simp [e,hω,hseq]
  let φ : Formula := .existsMem 1 (.pairMem 0 1 3)
  have hs := sep_mem M hM hS φ e he hr
  have eq : ZFSet.sep (fun x => φ.Eval (cons x e)) r = columnRange A := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep,φ,Formula.Eval,Formula.eval_pairMem,cons_zero,cons_succ,e]
    rw [omega_exists]
    simp only [pair_mem_sequenceSet,mem_columnRange]
    constructor
    · exact And.right
    · rintro ⟨n,rfl⟩
      exact ⟨(hrdef _).mpr ⟨_,hcols n,rfl⟩,⟨n,rfl⟩⟩
  exact eq ▸ hs

end
end TuringRigidity.SetModelColumns

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelOmegaJump
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSequences
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelIteration
open JumpIdealPresentation OracleJump
universe u
noncomputable section

theorem omegaJump_mem (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    (hJ : ∀ A ∈ reals M, jump A ∈ reals M)
    {p g : ZFSet.{u}} (hp : p ∈ M) (hpdef : PairingCode p) (hgM : g ∈ M)
    (hg : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ B = jump A)
    {A : Oracle} (hA : A ∈ reals M) : omegaJump A ∈ reals M := by
  obtain ⟨r,hr,hrdef⟩ := internal_reals M hM hPow hS hI
  let F : ZFSet.{u} → ZFSet.{u} := fun x => realSet (jump (oracleOf x))
  have hF : ∀ x ∈ r, F x ∈ r := by
    intro x hx
    obtain ⟨B,hB,rfl⟩ := (hrdef x).mp hx
    exact (hrdef _).mpr ⟨jump B,hJ B hB,by simp only [F,oracleOf_realSet]⟩
  have hfg : ∀ x ∈ r, ∀ y ∈ r, ZFSet.pair x y ∈ g ↔ y = F x := by
    intro x hx y hy
    obtain ⟨B,hB,rfl⟩ := (hrdef x).mp hx
    obtain ⟨C,hC,rfl⟩ := (hrdef y).mp hy
    simpa only [F,oracleOf_realSet,realSet_injective.eq_iff] using hg B hB C hC
  have hq := iterationSet_mem M hM hP hU hPow hS hI hr hgM F hF hfg
  have hiter : ∀ n, F^[n] (realSet A) = realSet (OracleJump.iterate A n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,F,oracleOf_realSet,OracleJump.iterate]
  have hs := sequence_mem_of_iteration M hM hP hU hPow hS hI hr F hF hq
    ((hrdef _).mpr ⟨A,hA,rfl⟩) (OracleJump.iterate A) hiter
  have hj : ∀ n, OracleJump.iterate A n ∈ reals M := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact hJ _ ih
  exact flatten_mem M hM hP hU hPow hS hI hr hrdef hp hpdef _ hj hs

theorem realClosure_of_arithmetic_graphs (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    (hL : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    (hJoin : ∀ {A B}, A ∈ reals M → B ∈ reals M → join A B ∈ reals M)
    (hJ : ∀ A ∈ reals M, jump A ∈ reals M)
    {p g : ZFSet.{u}} (hp : p ∈ M) (hpdef : PairingCode p) (hgM : g ∈ M)
    (hg : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ B = jump A) :
    PersistenceRealClosure.Closed (reals M) :=
  ⟨hL,hJoin,fun hA => omegaJump_mem M hM hP hU hPow hS hI hJ hp hpdef hgM hg hA⟩

end
end TuringRigidity.SetModelSequences

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelArithmeticInterface
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelArithmetic
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelSequences
open SetDegreeDecoding SetModelPersistence PersistentRestrictions PersistentPresentation
universe u
noncomputable section

theorem realClosure_of_lower_and_jump (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    (hL : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    (hJ : ∀ A ∈ reals M, OracleJump.jump A ∈ reals M)
    {g : ZFSet.{u}} (hgM : g ∈ M)
    (hg : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ B = OracleJump.jump A) :
    PersistenceRealClosure.Closed (reals M) :=
  realClosure_of_arithmetic_graphs M hM hP hU hPow hS hI hL
    (fun hA hB => join_mem M hM hP hU hPow hS hI hA hB) hJ
    (pairingSet_mem M hM hP hU hPow hS hI) pairingSet_code hgM hg

theorem persistent_model_sets (M : ZFSet.{u}) (hM : Transitive M)
    (hP : Pairing M) (hU : BoundedSetTheory.Union M) (hPow : PowerSet M)
    (hS : Separation M) (hI : Infinity M)
    (hL : ∀ {A B}, B ∈ reals M → Reduces A B → A ∈ reals M)
    (hJ : ∀ A ∈ reals M, OracleJump.jump A ∈ reals M)
    {g E : ZFSet.{u}} (hgM : g ∈ M)
    (hg : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ B = OracleJump.jump A)
    (hEM : E ∈ M) (hE : ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ E ↔ degree A = degree B)
    {I : CountableIdeal} {A : Oracle} (hA : Presented I A) (hAM : A ∈ reals M)
    (ρ : I ≃o I) (hρ : Persistent I ρ)
    (hz : degree (OracleJump.jump FixedArithmetic.zero) ∈ I.carrier) :
    idealSet I ∈ M ∧ automorphismSet ρ ∈ M :=
  persistent_decoding M hM hP hU hPow hS hI
    (realClosure_of_lower_and_jump M hM hP hU hPow hS hI hL hJ hgM hg)
    (pairingSet_mem M hM hP hU hPow hS hI) pairingSet_code hEM hE hA hAM ρ hρ hz

end
end TuringRigidity.SetModelArithmetic

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelInternalRelations
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSyntax
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelArithmetic SetModelFunctions
open BoundedDefinability UniformArithmetic Encodable
universe u
noncomputable section
variable {M : ZFSet.{u}}

theorem orderedPair_definable (C : Context M) (i j k : ℕ) :
    Definable M (fun e => e i = ZFSet.pair (e j) (e k)) :=
  ⟨.orderedPair (2*i) (2*j) (2*k),fun _ => ZFSet.omega,
    fun _ => C.omega_mem,fun e => by simp⟩

theorem binary_definition (C : Context M) (R : Oracle → Oracle → Prop)
    (hR : Arith (fun O _ => R (O 0) (O 1))) :
    Definable M (fun e => R (oracleOf (e 0)) (oracleOf (e 1))) := by
  obtain ⟨Q,hQ,hc⟩ := arith_definition C hR
  apply (hQ.existsParam C.omega_mem).congr
  intro e
  rw [omega_exists]
  constructor
  · rintro ⟨n,hn⟩
    exact (hc (cons (natSet n) e) n rfl).mp hn
  · intro h
    exact ⟨0,(hc (cons (natSet 0) e) 0 rfl).mpr h⟩

theorem internal_binary_relation (C : Context M) (R : Oracle → Oracle → Prop)
    (hR : Arith (fun O _ => R (O 0) (O 1))) :
    ∃ g ∈ M, ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ R A B := by
  obtain ⟨r,hr,hrc⟩ := internal_reals M C.transitive C.power C.separation C.infinity
  have hd := binary_definition C R hR
  let S := fun e : ℕ → ZFSet.{u} => ∃ x ∈ r, ∃ y ∈ r,
    e 0 = ZFSet.pair x y ∧ R (oracleOf x) (oracleOf y)
  have hS : Definable M S := by
    have h := ((orderedPair_definable C 2 1 0).and
      (hd.subst (fun i => if i=0 then 1 else 0))).existsParam hr
    exact h.existsParam hr
  let g := ZFSet.sep (fun z => S (cons z (fun _ => ZFSet.omega))) (ZFSet.prod r r)
  refine ⟨g,hS.sep_mem C (fun _ => ZFSet.omega) (fun _ => C.omega_mem) (C.prod_mem hr hr),?_⟩
  intro A hA B hB
  have ha : realSet A ∈ r := (hrc _).mpr ⟨A,hA,rfl⟩
  have hb : realSet B ∈ r := (hrc _).mpr ⟨B,hB,rfl⟩
  simp only [g,ZFSet.mem_sep,ZFSet.pair_mem_prod,ha,hb,true_and,S,cons_zero]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,h⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hxy
    simpa only [oracleOf_realSet] using h
  · intro h
    exact ⟨realSet A,ha,realSet B,hb,rfl,by simpa only [oracleOf_realSet] using h⟩

theorem jump_equal_arith : Arith (fun O _ => O 1 = OracleJump.jump (O 0)) := by
  have h := ((query_at (parameter_arith 1) (Primrec.const 0) right_primrec).iff
    (query_at (jump_arith (parameter_arith 0)) (Primrec.const 0) right_primrec)).all
  apply h.congr
  intro O v
  simp only [right,Nat.unpair_pair]
  constructor
  · intro hh
    funext n
    have hn := hh n
    cases ha : O 1 n <;> cases hb : OracleJump.jump (O 0) n <;> simp_all
  · intro h n
    rw [h]

theorem internal_jump_graph (C : Context M) :
    ∃ g ∈ M, ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ B = OracleJump.jump A :=
  internal_binary_relation C (fun A B => B = OracleJump.jump A) jump_equal_arith

theorem internal_degreeEquality_graph (C : Context M) :
    ∃ g ∈ M, ∀ A ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (realSet A) (realSet B) ∈ g ↔ degree A = degree B :=
  internal_binary_relation C (fun A B => degree A = degree B)
    (degree_equal_arith (parameter_arith 0) (parameter_arith 1))

end
end TuringRigidity.SetModelSyntax

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelArithmeticDischarge
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelSyntax
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelArithmetic SetModelFunctions
open SetDegreeDecoding PersistentRestrictions PersistentPresentation
universe u
noncomputable section
variable {M : ZFSet.{u}}

theorem realClosure (C : Context M) : PersistenceRealClosure.Closed (reals M) := by
  obtain ⟨g,hg,hgc⟩ := internal_jump_graph C
  exact realClosure_of_lower_and_jump M C.transitive C.pairing C.union C.power C.separation C.infinity
    (lower_mem C) (fun _ h => jump_mem C h) hg hgc

theorem persistent_sets (C : Context M)
    {I : CountableIdeal} {A : Oracle} (hA : Presented I A) (hAM : A ∈ reals M)
    (ρ : I ≃o I) (hρ : Persistent I ρ)
    (hz : degree (OracleJump.jump FixedArithmetic.zero) ∈ I.carrier) :
    idealSet I ∈ M ∧ automorphismSet ρ ∈ M := by
  obtain ⟨g,hg,hgc⟩ := internal_jump_graph C
  obtain ⟨E,hE,hEc⟩ := internal_degreeEquality_graph C
  exact persistent_model_sets M C.transitive C.pairing C.union C.power C.separation C.infinity
    (lower_mem C) (fun _ h => jump_mem C h) hg hgc hE hEc hA hAM ρ hρ hz

end
end TuringRigidity.SetModelSyntax

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelCountability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelCountability
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelFunctions
open BoundedDefinability SetModelSyntax SetDegreeDecoding SetModelSequences
open PersistentRestrictions PersistentPresentation EncodedForcing
universe u
noncomputable section

variable {M : ZFSet.{u}}

theorem countable_graph (C : Context M) {a : ZFSet.{u}} (ha : a ∈ M)
    (hc : InternallyCountable M a) :
    ∃ f ∈ M, FunctionGraph f ZFSet.omega a ∧
      ∀ y ∈ a, ∃ n : ℕ, ZFSet.pair (natSet n) y ∈ f := by
  obtain ⟨f,hf,hfc⟩ := hc
  have he : ∀ i, cons f (cons ZFSet.omega (fun _ => a)) i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [hf,C.omega_mem,ha]
  have hh := ((ontoFormula 0 1 2).absolute M C.transitive _ he).mp hfc
  rw [eval_ontoFormula] at hh
  refine ⟨f,hf,hh.1,?_⟩
  intro y hy
  simpa only [cons_zero,cons_succ,omega_exists] using hh.2 y hy

theorem choice_graph (C : Context M) (hCh : InternalChoice M)
    {a : ZFSet.{u}} (ha : a ∈ M) (hne : ∀ x ∈ a, ∃ y, y ∈ x) :
    ∃ f ∈ M, FunctionGraph f a (ZFSet.sUnion a) ∧
      ∀ x ∈ a, ∃ y ∈ x, ZFSet.pair x y ∈ f := by
  obtain ⟨f,hf,hfc⟩ := hCh a ha (fun x hx hxa => by
    obtain ⟨y,hy⟩ := hne x hxa
    exact ⟨y,C.transitive x hx y hy,hy⟩)
  have hu := union_mem M C.transitive C.union ha
  have he : ∀ i, cons f (cons a (fun _ => ZFSet.sUnion a)) i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [hf,ha,hu]
  exact ⟨f,hf,(eval_choiceFormula 0 1 2 _).mp
    (((choiceFormula 0 1 2).absolute M C.transitive _ he).mp hfc)⟩

theorem FunctionGraph.unique {f a b x y z : ZFSet.{u}} (h : FunctionGraph f a b)
    (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ b)
    (hxy : ZFSet.pair x y ∈ f) (hxz : ZFSet.pair x z ∈ f) : y = z := by
  obtain ⟨v,hv,hxv,hu⟩ := h.2 x hx
  exact (hu y hy hxy).trans (hu z hz hxz).symm

theorem composition_mem (C : Context M) {a b c f g : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hf : f ∈ M) (hg : g ∈ M) :
    ∃ q ∈ M, ∀ z, z ∈ q ↔ ∃ x ∈ a, ∃ y ∈ b, ∃ t ∈ c,
      z = ZFSet.pair x t ∧ ZFSet.pair x y ∈ f ∧ ZFSet.pair y t ∈ g := by
  let P := fun e : ℕ → ZFSet.{u} => ∃ x ∈ a, ∃ y ∈ b, ∃ t ∈ c,
    e 0 = ZFSet.pair x t ∧ ZFSet.pair x y ∈ f ∧ ZFSet.pair y t ∈ g
  have hP : Definable M P :=
    ((((orderedPair_definable C 3 2 0).and
      ((pairMem_param hf 2 1).and (pairMem_param hg 1 0))).existsParam hc).existsParam hb).existsParam ha
  let q := ZFSet.sep (fun z => P (cons z (fun _ => ZFSet.omega))) (ZFSet.prod a c)
  refine ⟨q,hP.sep_mem C _ (fun _ => C.omega_mem) (C.prod_mem ha hc),?_⟩
  intro z
  simp only [q,ZFSet.mem_sep,P,cons_zero]
  constructor
  · exact And.right
  · rintro ⟨x,hx,y,hy,t,ht,rfl,hf,hg⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hx,ht⟩,x,hx,y,hy,t,ht,rfl,hf,hg⟩

end
end TuringRigidity.SetModelCountability

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelCountablePresentation
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelCountability
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelFunctions SetModelArithmetic
open BoundedDefinability SetModelSyntax SetDegreeDecoding SetModelSequences
open PersistentRestrictions PersistentPresentation EncodedForcing
universe u
noncomputable section
variable {M : ZFSet.{u}}

theorem countable_presentation (C : Context M) (hCh : InternalChoice M)
    (I : CountableIdeal) (hI : idealSet I ∈ M)
    (hct : InternallyCountable M (idealSet I)) :
    ∃ A ∈ reals M, Presented I A := by
  obtain ⟨q,hq,hqf,hqo⟩ := countable_graph C hI hct
  have hne : ∀ x ∈ idealSet I, ∃ y, y ∈ x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (mem_idealSet I x).mp hx
    obtain ⟨B,rfl⟩ := degree_surjective a
    exact ⟨realSet B,(real_mem_degreeSet B _).mpr rfl⟩
  obtain ⟨g,hg,hgf,hgc⟩ := choice_graph C hCh hI hne
  let u := ZFSet.sUnion (idealSet I)
  have hu : u ∈ M := union_mem M C.transitive C.union hI
  have hex (n : ℕ) : ∃ B : Oracle, degree B ∈ I.carrier ∧ realSet B ∈ u ∧
      ZFSet.pair (natSet n) (degreeSet (degree B)) ∈ q ∧
      ZFSet.pair (degreeSet (degree B)) (realSet B) ∈ g := by
    obtain ⟨d,hd,hnd,_⟩ := hqf.2 (natSet n) ((mem_omega _).mpr ⟨n,rfl⟩)
    obtain ⟨x,hx,hdx⟩ := hgc d hd
    obtain ⟨a,ha,hda⟩ := (mem_idealSet I d).mp hd
    rw [hda] at hx
    obtain ⟨B,hxB,hBa⟩ := (mem_degreeSet a x).mp hx
    refine ⟨B,by simpa only [hBa] using ha,?_,?_,?_⟩
    · exact ZFSet.mem_sUnion.mpr ⟨d,hd,by simpa only [hda,←hxB] using hx⟩
    · simpa only [hda,←hBa] using hnd
    · simpa only [hda,hxB,←hBa] using hdx
  choose B hB using hex
  obtain ⟨p,hp,hpc⟩ := composition_mem C C.omega_mem hI hu hq hg
  have hseq : p = sequenceSet B := by
    apply ZFSet.ext
    intro z
    rw [hpc,mem_sequenceSet]
    constructor
    · rintro ⟨x,hx,d,hd,t,ht,hz,hxd,hdt⟩
      obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
      have hd' : d = degreeSet (degree (B n)) := hqf.unique
        ((mem_omega _).mpr ⟨n,rfl⟩) hd ((mem_idealSet I _).mpr ⟨_,(hB n).1,rfl⟩)
        hxd (hB n).2.2.1
      have ht' : t = realSet (B n) := hgf.unique hd ht (hB n).2.1 hdt
        (by simpa only [hd'] using (hB n).2.2.2)
      exact ⟨n,by rw [hz,ht']⟩
    · rintro ⟨n,rfl⟩
      exact ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,degreeSet (degree (B n)),
        (mem_idealSet I _).mpr ⟨_,(hB n).1,rfl⟩,realSet (B n),(hB n).2.1,rfl,
        (hB n).2.2.1,(hB n).2.2.2⟩
  have hBM (n : ℕ) : B n ∈ reals M := C.transitive u hu _ (hB n).2.1
  obtain ⟨r,hr,hrc⟩ := internal_reals M C.transitive C.power C.separation C.infinity
  let A : Oracle := fun v => B (Nat.unpair v).1 (Nat.unpair v).2
  have hAM : A ∈ reals M := flatten_mem M C.transitive C.pairing C.union C.power
    C.separation C.infinity hr hrc C.pairing_mem pairingSet_code B hBM (hseq ▸ hp)
  have hcol (n : ℕ) : columns A n = B n := by
    funext k
    simp only [columns,A,Nat.unpair_pair]
  refine ⟨A,hAM,?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨n,hn⟩ := hqo (degreeSet a) ((mem_idealSet I _).mpr ⟨a,ha,rfl⟩)
    have he := hqf.unique ((mem_omega _).mpr ⟨n,rfl⟩)
      ((mem_idealSet I _).mpr ⟨_,(hB n).1,rfl⟩) ((mem_idealSet I _).mpr ⟨a,ha,rfl⟩)
      (hB n).2.2.1 hn
    exact ⟨n,by rw [hcol]; exact degreeSet_injective he⟩
  · rintro ⟨n,hn⟩
    rw [hcol] at hn
    exact hn ▸ (hB n).1

end
end TuringRigidity.SetModelCountability

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelPresentedCountability
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelCountability
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelFunctions SetModelArithmetic
open SetPresentationDecoding SetDegreeDecoding SetModelSequences SetModelColumns SetModelSyntax
open PersistentRestrictions PersistentPresentation EncodedForcing
universe u
noncomputable section
variable {M : ZFSet.{u}}

theorem ideal_mem_of_presentation (C : Context M) {I : CountableIdeal} {A : Oracle}
    (hA : Presented I A) (hAM : A ∈ reals M) : idealSet I ∈ M := by
  obtain ⟨r,hr,hrc⟩ := internal_reals M C.transitive C.power C.separation C.infinity
  obtain ⟨E,hE,hEc⟩ := internal_degreeEquality_graph C
  have hcols : ∀ n, columns A n ∈ reals M :=
    fun n => lower_mem C hAM (CodingExtraction.column_projection_reduces A n)
  have hs := columns_mem M C.transitive C.pairing C.union C.power C.separation C.infinity
    (lower_mem C) C.pairing_mem pairingSet_code hAM
  have ha := columnRange_mem M C.transitive C.power C.separation C.infinity hcols hs
  have hi := quotient_mem M C.transitive C.power C.separation hr hE ha
  have he := quotient_eq_idealSet M (lower_mem C) hrc hEc hA (mem_columnRange A) hcols
  exact he ▸ hi

theorem degreeSequence_mem (C : Context M) {I : CountableIdeal} {A : Oracle}
    (hA : Presented I A) (hAM : A ∈ reals M) : degreeSequence.{u} A ∈ M := by
  obtain ⟨r,hr,hrc⟩ := internal_reals M C.transitive C.power C.separation C.infinity
  obtain ⟨E,hE,hEc⟩ := internal_degreeEquality_graph C
  have hcols : ∀ n, columns A n ∈ reals M :=
    fun n => lower_mem C hAM (CodingExtraction.column_projection_reduces A n)
  have hs := columns_mem M C.transitive C.pairing C.union C.power C.separation C.infinity
    (lower_mem C) C.pairing_mem pairingSet_code hAM
  have hi := ideal_mem_of_presentation C hA hAM
  let e := cons ZFSet.omega (cons r (cons (sequenceSet (columns A)) (cons (idealSet I) (fun _ => E))))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|_|_|i <;> simp [e,C.omega_mem,hr,hs,hi,hE]
  have hp := sep_mem M C.transitive C.separation degreeSequenceFormula e he
    (C.prod_mem C.omega_mem hi)
  have eq : ZFSet.sep (fun z => degreeSequenceFormula.Eval (cons z e))
      (ZFSet.prod ZFSet.omega (idealSet I)) = degreeSequence A := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,degreeSequenceFormula,Formula.Eval,Formula.eval_orderedPair,
      Formula.eval_pairMem,eval_classFormula,cons_zero,cons_succ,e,mem_degreeSequence]
    constructor
    · rintro ⟨_,n,hn,x,hx,c,hc,hz,hnx,hcx⟩
      obtain ⟨k,rfl⟩ := (mem_omega n).mp hn
      have hx' := (pair_mem_sequenceSet _ _ _).mp hnx
      have hc' : c = degreeSet (degree (columns A k)) := by
        rw [hcx,hx']
        exact class_eq_degreeSet M (lower_mem C) hrc hEc (hcols k)
      exact ⟨k,by rw [hz,hc']⟩
    · rintro ⟨n,rfl⟩
      have hn : natSet.{u} n ∈ ZFSet.omega := (mem_omega _).mpr ⟨n,rfl⟩
      have hdn : degreeSet (degree (columns A n)) ∈ idealSet I :=
        (mem_idealSet I _).mpr ⟨_,(hA _).mpr ⟨n,rfl⟩,rfl⟩
      refine ⟨ZFSet.pair_mem_prod.mpr ⟨hn,hdn⟩,natSet n,hn,realSet (columns A n),
        (hrc _).mpr ⟨_,hcols n,rfl⟩,_,hdn,rfl,(pair_mem_sequenceSet _ _ _).mpr rfl,?_⟩
      exact (class_eq_degreeSet M (lower_mem C) hrc hEc (hcols n)).symm
  exact eq ▸ hp

theorem countable_of_presentation (C : Context M) {I : CountableIdeal} {A : Oracle}
    (hA : Presented I A) (hAM : A ∈ reals M) : InternallyCountable M (idealSet I) := by
  have hs := degreeSequence_mem C hA hAM
  have hi := ideal_mem_of_presentation C hA hAM
  let e := cons (degreeSequence A) (cons ZFSet.omega (fun _ => idealSet I))
  have he : ∀ i, e i ∈ M := by
    intro i
    rcases i with _|_|i <;> simp [e,hs,C.omega_mem,hi]
  refine ⟨degreeSequence A,hs,((ontoFormula 0 1 2).absolute M C.transitive e he).mpr ?_⟩
  rw [eval_ontoFormula]
  change FunctionGraph (degreeSequence A) ZFSet.omega (idealSet I) ∧ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨n,rfl⟩ := (mem_degreeSequence A z).mp hz
    exact ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,_,
      (mem_idealSet I _).mpr ⟨_,(hA _).mpr ⟨n,rfl⟩,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mem_omega x).mp hx
    refine ⟨_,(mem_idealSet I _).mpr ⟨_,(hA _).mpr ⟨n,rfl⟩,rfl⟩,
      (pair_mem_degreeSequence _ _ _).mpr rfl,?_⟩
    intro z hz hnz
    exact (pair_mem_degreeSequence _ _ _).mp hnz
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (mem_idealSet I y).mp hy
    obtain ⟨n,hn⟩ := (hA a).mp ha
    exact ⟨natSet n,(mem_omega _).mpr ⟨n,rfl⟩,(pair_mem_degreeSequence _ _ _).mpr
      (congrArg degreeSet hn.symm)⟩

end
end TuringRigidity.SetModelCountability

end OAI
end

section
-- module Solutions.OAIQ064_DR.DegreeRigidity_SetModels_SetModelCountableExtensions
attribute [-instance] _root_.OAI.TuringRigidity.LocalSourceEquation.instSemilatticeSupSubtypeDegreeMemSetCarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.SetModelCountability
open BoundedSetTheory TransitiveNameModel SetModelReals SetModelFunctions SetModelSyntax
open SetDegreeDecoding PersistentRestrictions PersistentPresentation EncodedForcing
universe u
noncomputable section
variable {M : ZFSet.{u}}

theorem persistent_countable_extensions_oai (C : Context M) (hCh : InternalChoice M)
    (I : CountableIdeal) (hI : idealSet I ∈ M) (hct : InternallyCountable M (idealSet I))
    (ρ : I ≃o I) (hρ : Persistent I ρ)
    (hz : degree (OracleJump.jump FixedArithmetic.zero) ∈ I.carrier)
    {X : Oracle} (hX : X ∈ reals M) :
    ∃ (J : CountableIdeal) (σ : J ≃o J) (hIJ : I.carrier ⊆ J.carrier),
      degree X ∈ J.carrier ∧ Extends hIJ ρ σ ∧ Persistent J σ ∧
      idealSet J ∈ M ∧ automorphismSet σ ∈ M ∧ InternallyCountable M (idealSet J) := by
  obtain ⟨A,hAM,hA⟩ := countable_presentation C hCh I hI hct
  let B := join A X
  let J := JumpIdeal.generated (degree B)
  let H := JumpIdealPresentation.presentation B
  have hH : Presented J H := JumpIdealPresentation.presents B
  have hHM : H ∈ reals M := (realClosure C).presentation ((realClosure C).join hAM hX)
  have hIJ : I.carrier ⊆ J.carrier := by
    intro y hy
    obtain ⟨n,rfl⟩ := (hA y).mp hy
    exact J.lower ((CodingExtraction.column_projection_reduces A n).trans
      (reduces_join_left A X)) (JumpIdeal.includes _)
  have hXJ : degree X ∈ J.carrier := J.lower (reduces_join_right A X) (JumpIdeal.includes _)
  obtain ⟨σ,he,hσ⟩ := PersistentExtension.source_4_1_10 I J ρ hρ hz hIJ (JumpIdeal.closed _)
  have hs := persistent_sets C hH hHM σ hσ (hIJ hz)
  exact ⟨J,σ,hIJ,hXJ,he,hσ,hs.1,hs.2,countable_of_presentation C hH hHM⟩

end
end TuringRigidity.SetModelCountability

end OAI
end

theorem solution.{u} : type_of% @OAI.TuringRigidity.SetModelCountability.persistent_countable_extensions_oai.{u} := @OAI.TuringRigidity.SetModelCountability.persistent_countable_extensions_oai.{u}
