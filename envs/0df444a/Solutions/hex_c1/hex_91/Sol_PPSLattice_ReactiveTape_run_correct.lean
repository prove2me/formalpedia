-- Prove2me | solution 1 for PPSLattice.ReactiveTape.run_correct
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:57:38.737023+00:00
-- url     : https://prove2.me/submissions/71a1b022-8b65-4b65-b525-37838848cc2c

import Definitions.hex_13.hex_da.Def_PPSLattice_ReactiveTape
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

end PPSLattice
namespace PPSLattice

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

end PPSLattice
namespace PPSLattice

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

end PPSLattice
namespace PPSLattice
namespace ReactiveTape

theorem step_poly (f : Step) (hf : Poly f) : Poly (step f) := by
  let request (p : State × Bool) := p.1
  have hTape : Poly (fun p : State × Bool => p.1.2.2) := by fun_prop
  have hSlots : Poly (fun p : State × Bool => p.1.1.2.2.length) := by fun_prop
  have hFrame : Poly (fun p : State × Bool => p.1.2.1) := by fun_prop
  let fromStep (p : State × Bool) :=
    f (p.1.1.1,p.1.2.1.2.2,p.1.2.2.take p.1.1.2.2.length)
  have hr : Poly fromStep := Poly.comp (f := f) hf
    (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (takeBits_poly hTape hSlots)))
  let out (p : State × Bool) := if p.1.2.1.1 then p.1.2.1 else fromStep p
  have hDone : Poly (fun p : State × Bool => decide (p.1.2.1.1 = true)) := by
    simpa using (show Poly (fun p : State × Bool => p.1.2.1.1) by fun_prop)
  have hOut : Poly out := Poly.ite_prop hDone hFrame hr
  have hFlag := Poly.comp Poly.fst hOut
  have hBit := Poly.comp (Poly.comp Poly.fst Poly.snd) hOut
  have hData := takeBits_poly (Poly.comp (Poly.comp Poly.snd Poly.snd) hOut)
    (show Poly (fun p : State × Bool => p.1.1.2.1.length) by fun_prop)
  exact Poly.pair (by fun_prop) (Poly.pair (Poly.pair hFlag (Poly.pair hBit hData)) (dropBits_poly hTape hSlots))

private theorem step_bounds (f : Step) (s : State) (u : Bool) :
    (step f (s,u)).1 = s.1 ∧
      (step f (s,u)).2.1.2.2.length ≤ s.1.2.1.length ∧
      (step f (s,u)).2.2.length ≤ s.2.2.length := by
  dsimp [step]
  exact ⟨rfl,List.length_take_le _ _,by simp⟩

private theorem fold_bounds (f : Step) (as : Str) (s : State) :
    let r := as.foldl (fun s b => step f (s,b)) s
    r.1 = s.1 ∧ r.2.1.2.2.length ≤ max s.2.1.2.2.length s.1.2.1.length ∧
      r.2.2.length ≤ s.2.2.length := by
  induction as generalizing s with
  | nil => exact ⟨rfl,le_max_left _ _,le_refl _⟩
  | cons b as ih =>
    obtain ⟨hr,hm,ht⟩ := ih (step f (s,b))
    obtain ⟨hc,hm',ht'⟩ := step_bounds f s b
    refine ⟨hr.trans hc,hm.trans ?_,ht.trans ht'⟩
    rw [hc,max_eq_right hm']
    exact le_max_right _ _

private theorem frame_enc_length (s : Frame) : (enc s).length = 3*s.2.2.length+6 := by
  change (encodePair encodeBool (encodePair encodeBool (encodeList encodeBool)) s).length = _
  simp [encodePair_length, encodeBool, BooleanLists.length]
  omega

private theorem fold_size_bound (f : Step) (as : Str) (s : State) (pre suf : Str)
    (_ : as = pre++suf) :
    (enc (pre.foldl (fun s b => step f (s,b)) s)).length ≤
      ((4 : Polynomial ℕ)*X+4).eval (enc (as,s)).length := by
  let r := pre.foldl (fun s b => step f (s,b)) s
  obtain ⟨hCfg,hFrame,hTape⟩ := fold_bounds f pre s
  have hGuard : s.1.2.1.length ≤ (enc s.1).length := by
    change s.1.2.1.length ≤ (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s.1).length
    simp only [encodePair_length, BooleanLists.length]
    omega
  change (enc r).length ≤ _
  have hSize (t : State) : (enc t).length = 2*(enc t.1).length+1+
      (2*(enc t.2.1).length+1+(enc t.2.2).length) := by
    have h₁ : (enc t).length = 2*(enc t.1).length+1+(enc t.2).length :=
      encodePair_length (α:=Config) (β:=Frame × Str) enc enc t
    have h₂ : (enc t.2).length = 2*(enc t.2.1).length+1+(enc t.2.2).length :=
      encodePair_length (α:=Frame) (β:=Str) enc enc t.2
    rw [h₁,h₂]
  have hA : (enc (as,s)).length = 2*(enc as).length+1+(enc s).length := encodePair_length _ _ _
  change r.1 = s.1 at hCfg
  change r.2.2.length ≤ s.2.2.length at hTape
  rw [hSize r,hA,hSize s,hCfg,frame_enc_length,frame_enc_length]
  change _ ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have ht : (enc r.2.2).length ≤ (enc s.2.2).length := by
    change (encodeList encodeBool r.2.2).length ≤ (encodeList encodeBool s.2.2).length
    simp only [BooleanLists.length]
    omega
  change r.2.1.2.2.length ≤ max _ _ at hFrame
  omega

theorem fold_poly (f : Step) (hf : Poly f) :
    Poly (fun p : Str × State => p.1.foldl (fun s b => step f (s,b)) p.2) :=
  ⟨(step_poly f hf).program.listFold false ((4 : Polynomial ℕ)*X+4) (fold_size_bound f)⟩
theorem run_poly (f : Step) (hf : Poly f) : Poly (run f) := by
  have hFold := fold_poly f hf
  have hEnd : Poly (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) := by
    have hBit := Poly.list_head_comp false (show Poly (fun s : State => s.2.2) by fun_prop)
    rw [show (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) =
      fun s => if s.2.1.1 = true then s.2.1.2.1 else s.2.2.head?.getD false by
        funext s; simp]
    have hDone : Poly (fun s : State => decide (s.2.1.1 = true)) := by
      simpa using (show Poly (fun s : State => s.2.1.1) by fun_prop)
    exact Poly.ite_prop hDone (by fun_prop) hBit
  exact Poly.comp (f := fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) hEnd hFold
private theorem fold_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) :
    (as.foldl (fun s b => step f (s,b)) s).2.1.1 = true ∧
    (as.foldl (fun s b => step f (s,b)) s).2.1.2.1 = s.2.1.2.1 := by
  induction as generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons b as ih =>
    have hs : (step f (s,b)).2.1.1 = true := by simp [step,h]
    have hb : (step f (s,b)).2.1.2.1 = s.2.1.2.1 := by simp [step,h]
    obtain ⟨h₁,h₂⟩ := ih (step f (s,b)) hs
    exact ⟨h₁,h₂.trans hb⟩

theorem run_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) : run f (as,s) = s.2.1.2.1 := by
  obtain ⟨h₁,h₂⟩ := fold_terminal f as s h
  unfold run
  dsimp only
  rw [if_pos h₁]
  exact h₂

private theorem bind_congr_fair_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

/-- The compiled fold on a single fair tape has the exact recursive
independent-coin game law. The last fair bit implements fuel exhaustion. -/
theorem run_uniform (f : Step) (cfg : Config) (fuel frame : Str) (bit : Bool) :
    (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map
      (fun tape => run f (fuel,cfg,(false,bit,frame),tape)) =
      law f cfg fuel.length frame := by
  induction fuel generalizing frame bit with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,law]
    change (AvgPHETH.uniformDist (0+1)).map (fun tape => tape.headD false) = PMF.uniformOfFintype Bool
    rw [uniformDist_succ,uniformDist_zero,PMF.map_bind]
    simp [PMF.pure_map]
  | cons head fuel ih =>
    let w := cfg.2.2.length
    let k := fuel.length*w+1
    have hl : (head :: fuel).length*w+1 = w+k := by
      simp [w,k,Nat.succ_mul]
      omega
    rw [hl, ← uniformDist_append, PMF.map_bind]
    change ((AvgPHETH.uniformDist w).bind (fun pref => _)) = _
    rw [show (head :: fuel).length = fuel.length+1 from rfl, law]
    apply bind_congr_fair_support
    intro pref hp
    have hlen := uniformDist_support_length w hp
    let next := f (cfg.1,frame,pref)
    have hstep (suff : Str) :
        step f ((cfg,(false,bit,frame),pref++suff),head) =
          (cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      unfold step
      dsimp only [Prod.fst,Prod.snd]
      simp only [Bool.false_eq_true, if_false]
      rw [List.take_left' hlen,List.drop_left' hlen]
    rw [PMF.map_comp]
    have hfunc : ((fun tape => run f (head :: fuel,cfg,(false,bit,frame),tape)) ∘ (pref ++ ·)) =
        fun suff => run f (fuel,cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      funext suff
      unfold Function.comp run
      dsimp only [Prod.fst,Prod.snd,List.foldl_cons]
      rw [hstep]
    rw [hfunc]
    change _ = (if next.1 then PMF.pure next.2.1 else law f cfg fuel.length (next.2.2.take cfg.2.1.length))
    cases h : next.1 with
    | true =>
      simp only [if_true]
      have he : (fun suff => run f (fuel,cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff)) =
          Function.const Str next.2.1 :=
        funext (fun suff => run_terminal f fuel (cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff) rfl)
      rw [he,PMF.map_const]
    | false =>
      exact ih (next.2.2.take cfg.2.1.length) next.2.1

end ReactiveTape
end PPSLattice


theorem solution (f : PPSLattice.ReactiveTape.Step) (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) :
    OAI.MetricKMedian.Binary.Automatic.Poly (PPSLattice.ReactiveTape.run f) ∧
    ∀ (cfg : PPSLattice.ReactiveTape.Config) (fuel frame : QAlgorithms.Complexity.Str) (bit : Bool),
      (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map
        (fun tape => PPSLattice.ReactiveTape.run f (fuel,cfg,(false,bit,frame),tape)) =
      PPSLattice.ReactiveTape.law f cfg fuel.length frame :=
  ⟨PPSLattice.ReactiveTape.run_poly f hf, PPSLattice.ReactiveTape.run_uniform f⟩
