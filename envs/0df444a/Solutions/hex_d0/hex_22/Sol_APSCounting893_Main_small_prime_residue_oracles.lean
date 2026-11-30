-- Prove2me | solution 1 for APSCounting893.Main.small_prime_residue_oracles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:06.715132+00:00
-- url     : https://prove2.me/submissions/d33072e7-de0e-47ad-9f80-392e05842549

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_b4.hex_fa.Def_APSCounting893_Main_SmallPrimeResidueOracles
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Theorems.hex_33.hex_ab.Thm_APSCounting893_Main_bounded_least_witness_graph_in_ch
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma boundedLeastValue_lt (A : Language) (a b : ℕ) (x : Word) :
    boundedLeastValue A a b x < 2^polyBound a b x.length := by
  classical
  unfold boundedLeastValue
  split_ifs with h
  · exact (Nat.find_spec h).1
  · positivity

lemma AtCHLevel.bounded_least_graph {A : Language} {j : ℕ} (hA : AtCHLevel j A) (a b : ℕ) :
    AtCHLevel (j+8) (NaturalGraphLanguage (boundedLeastValue A a b)) :=
  bounded_least_witness_graph_in_ch A j a b hA
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma modularPowerStep_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (modularPowerStep p z b).1 < max 2 p ∧ (modularPowerStep p z b).2 < max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  cases b <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

lemma modularPowerFold_bound (p : ℕ) (w : List Bool) (z : ℕ × ℕ)
    (hz : z.1 < max 2 p ∧ z.2 < max 2 p) :
    (w.foldl (modularPowerStep p) z).1 < max 2 p ∧
      (w.foldl (modularPowerStep p) z).2 < max 2 p := by
  induction w generalizing z with
  | nil => exact hz
  | cons b w ih => exact ih _ (modularPowerStep_bound p z b)

lemma modularPowerFold_cast (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    ((w.foldl (modularPowerStep p) z).1 : ZMod (max 2 p))=
      (z.1 : ZMod (max 2 p))*(z.2 : ZMod (max 2 p))^(ofBits w) := by
  induction w generalizing z with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [List.foldl_cons,ih]
    cases b with
    | false =>
      simp only [modularPowerStep,Bool.false_eq_true,ite_false,ofBits,List.foldr_cons,Nat.bit_false,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul]
    | true =>
      simp only [modularPowerStep,ite_true,ofBits,List.foldr_cons,Nat.bit_true,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul,pow_succ]
      ring

lemma modularPowerFold_value (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    (w.foldl (modularPowerStep p) z).1 % max 2 p=
      (z.1*z.2^(ofBits w))%max 2 p := by
  have hh := modularPowerFold_cast p w z
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_mul,Nat.cast_pow] using hh)

lemma modularPower_eq_pow_mod (a e p : ℕ) : modularPower a e p=a^e%max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  have hb := (modularPowerFold_bound p e.bits (1%max 2 p,a%max 2 p)
    ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩).1
  change modularPower a e p < max 2 p at hb
  have hv : (modularPower a e p : ZMod (max 2 p))=(a : ZMod (max 2 p))^e := by
    simpa only [modularPower,ofBits,Nat.foldr_bit_bits,ZMod.natCast_mod,Nat.cast_one,one_mul]
      using modularPowerFold_cast p e.bits (1%max 2 p,a%max 2 p)
  have hh := (ZMod.natCast_eq_natCast_iff' (modularPower a e p) (a^e) (max 2 p)).mp
    (by simpa only [Nat.cast_pow] using hv)
  rwa [Nat.mod_eq_of_lt hb] at hh

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_power_modulus : ComputableTidilyInPolyTime (fun p : ℕ => max 2 p) encNat encNat := by
  have hi := id' (encIn:=encNat)
  have hc := binary_le' (const 2) hi
  have hh := ite_decide hc hi (const 2)
  apply hh.of_enc_eq
  intro p
  by_cases hp : 2 ≤ p
  · simp only [if_pos hp,max_eq_right hp]
  · simp only [if_neg hp,max_eq_left (by omega : p ≤ 2)]

lemma native_modularPowerStep : ComputableTidilyInPolyTime
    (fun q : (ℕ × (ℕ × ℕ)) × Bool => modularPowerStep q.1.1 q.1.2 q.2)
    (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat) := by
  have hi := id' (encIn:=encPair (encPair encNat (encPair encNat encNat)) encBool)
  have hp := native_power_modulus.comp hi.fst'.fst'
  have hs := hi.fst'.snd'.fst'
  have ht := hi.fst'.snd'.snd'
  have hyes := binary_mod' (binary_mul' hs ht) hp
  have hno := binary_mod' hs hp
  have hfirst := hi.snd'.cond hyes hno
  have hsecond := binary_mod' (binary_mul' ht ht) hp
  exact hfirst.prod hsecond

lemma power_modulus_bits (p : ℕ) : (max 2 p).bits.length ≤ p.bits.length+2 := by
  by_cases hp : 2 ≤ p
  · rw [max_eq_right hp];omega
  · rw [max_eq_left (by omega : p ≤ 2)]
    change 2 ≤ p.bits.length+2
    omega

lemma modularPowerStep_encoding_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (encPair encNat encNat (modularPowerStep p z b)).length ≤ 3*p.bits.length+7 := by
  have hz := modularPowerStep_bound p z b
  have hsize (v : ℕ) (hv : v < max 2 p) : v.bits.length ≤ p.bits.length+2 := by
    have hh : v.bits.length ≤ (max 2 p).bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_of_lt hv)
    exact hh.trans (power_modulus_bits p)
  have h1 := hsize _ hz.1
  have h2 := hsize _ hz.2
  simp only [length_encPair,encNat_apply]
  omega

lemma native_modularPower : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modularPower q.2.1 q.2.2 q.1)
    (encPair encNat (encPair encNat encNat)) encNat := by
  let encI := encPair encNat (encPair encNat encNat)
  have hinput := id' (encIn:=encI)
  have hp := native_power_modulus.comp hinput.fst'
  have hinit := (binary_mod' (const 1) hp).prod (binary_mod' hinput.snd'.fst' hp)
  have hlist := natBits.comp hinput.snd'.snd'
  have hi := fst (encPair encI (encPair encNat encNat)) encBool
  have hb := snd (encPair encI (encPair encNat encNat)) encBool
  have hstep := native_modularPowerStep.comp ((hi.fst'.fst'.prod hi.snd').prod hb)
  have hfold : ComputableTidilyInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => q.2.2.bits.foldl (modularPowerStep q.1)
        (1%max 2 q.1,q.2.1%max 2 q.1)) encI (encPair encNat encNat) := by
    apply foldlWithInput_of_bounded_growth (growth:=fun q : ℕ × (ℕ × ℕ) => 3*q.1.bits.length+7)
      hinit ⟨hlist,hstep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 10 1 ?_,?_⟩
    · intro q
      have hp := length_le_encPair_left encNat (encPair encNat encNat) q
      simp only [encNat_apply] at hp
      simp only [pow_one]
      dsimp only [encI]
      omega
    · intro q z b _
      exact (modularPowerStep_encoding_bound q.1 z b).trans (Nat.le_add_left _ _)
  exact hfold.fst'

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] discreteLogPredicate discreteLogInput discreteLogValue boundedLeastValue Nat.find
lemma native_discreteLogPredicate : ComputableTidilyInPolyTime discreteLogPredicate encBits encBool := by
  have hx := ComputableTidilyInPolyTime.unframe
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hx)
  have htail := ComputableTidilyInPolyTime.dropFrame.comp hx
  have hg := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp htail)
  have ha := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp htail)
  have he := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hlt := binary_lt' he (binary_sub' hp (const 1))
  have hpow := native_modularPower.comp (hp.prod (hg.prod he))
  have hh := bool_and' hlt (decide_eq' hpow ha)
  exact hh.of_enc_eq (fun q => by unfold discreteLogPredicate;rfl)

lemma discreteLogPredicate_code (p g a e : ℕ) (hp : 2 ≤ p) :
    discreteLogPredicate (Turing.MultiTapeTM.frame (discreteLogInput p g a)++e.bits)=true ↔
      e < p-1 ∧ g^e%p=a := by
  simp only [discreteLogPredicate,discreteLogInput,unframe_frame_append,dropFrame_frame_append,
    unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits,Bool.and_eq_true,decide_eq_true_eq,
    modularPower_eq_pow_mod,max_eq_right hp]

lemma discreteLogInput_length (p g a : ℕ) :
    p.bits.length ≤ (discreteLogInput p g a).length := by
  have hh := length_unframe_add_dropFrame_le (discreteLogInput p g a)
  simp only [discreteLogInput,unframe_pairWord] at hh
  simp only [discreteLogInput] at ⊢
  omega

lemma boundedLeastValue_witness_mem (A : Language) (a b : ℕ) (x : Word)
    (h : ∃ e : ℕ,e < 2^polyBound a b x.length ∧ A (Turing.MultiTapeTM.frame x++e.bits)) :
    boundedLeastValue A a b x < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++(boundedLeastValue A a b x).bits) := by
  classical
  unfold boundedLeastValue
  rw [dif_pos h]
  exact Nat.find_spec h

lemma discreteLogValue_spec (p g a : ℕ) (hp : 2 ≤ p)
    (hex : ∃ e : ℕ,e < p-1 ∧ g^e%p=a) :
    discreteLogValue (discreteLogInput p g a) < p-1 ∧
      g^(discreteLogValue (discreteLogInput p g a))%p=a := by
  classical
  let x := discreteLogInput p g a
  have hpB : p < 2^polyBound 1 1 x.length := by
    have hn : p < 2^p.bits.length := by
      simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt p.bits
    exact hn.trans_le (Nat.pow_le_pow_right (by decide)
      (by simp only [polyBound,pow_one,one_mul]
          exact (discreteLogInput_length p g a).trans (Nat.le_succ _)))
  have h : ∃ e : ℕ,e < 2^polyBound 1 1 x.length ∧
      discreteLogPredicate (Turing.MultiTapeTM.frame x++e.bits)=true := by
    obtain ⟨e,he,hpow⟩ := hex
    exact ⟨e,(by omega), (discreteLogPredicate_code p g a e hp).mpr ⟨he,hpow⟩⟩
  unfold discreteLogValue
  change (boundedLeastValue _ 1 1 x) < p-1 ∧ g^(boundedLeastValue _ 1 1 x)%p=a
  have hs := boundedLeastValue_witness_mem (fun q => discreteLogPredicate q=true) 1 1 x h
  exact (discreteLogPredicate_code p g a (boundedLeastValue (fun q => discreteLogPredicate q=true) 1 1 x) hp).mp hs.2

lemma discreteLogValue_graph_in_ch : AtCHLevel 8 (NaturalGraphLanguage discreteLogValue) := by
  have hP : AtCHLevel 0 (fun q => discreteLogPredicate q=true) :=
    native_polynomial_simulation.2 discreteLogPredicate native_discreteLogPredicate.computableInPolyTime (fun _ => False)
  simpa only [discreteLogValue] using hP.bounded_least_graph 1 1

lemma discreteLogValue_length (x : Word) : (discreteLogValue x).bits.length ≤ x.length+1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  simpa only [discreteLogValue,polyBound,pow_one,one_mul] using
    boundedLeastValue_lt (fun q => discreteLogPredicate q=true) 1 1 x
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma prime_field_bounded_discrete_logs (p : ℕ) (hp : p.Prime) :
    ∃ g : ℕ,g<p ∧ ∀ a : ℕ,0<a → a<p → ∃ e : ℕ,e<p-1 ∧ g^e%p=a := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  refine ⟨(g : ZMod p).val,ZMod.val_lt _,?_⟩
  intro a ha hpa
  have hanz : (a : ZMod p)≠0 := by
    intro h
    have he := congrArg ZMod.val h
    have hh : a=0 := by simpa only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hpa] using he
    omega
  obtain ⟨e,he⟩ := hg (Units.mk0 (a : ZMod p) hanz)
  let r := e%orderOf g
  have hgorder : orderOf g=Fintype.card ((ZMod p)ˣ) := by
    rw [←Nat.card_eq_fintype_card]
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro u
    exact mem_powers_iff_mem_zpowers.mp (hg u)
  have horder : orderOf g=p-1 := by
    rw [hgorder]
    simp only [ZMod.card_units_eq_totient,Nat.totient_prime hp]
  refine ⟨r,?_,?_⟩
  · exact (Nat.mod_lt e (by omega : 0<orderOf g)).trans_le (by omega)
  · have hr : g^r=Units.mk0 (a : ZMod p) hanz := by
      rw [show r=e%orderOf g by rfl,pow_mod_orderOf]
      exact he
    have hh : (((g : ZMod p).val^r : ℕ) : ZMod p)=(a : ZMod p) := by
      simpa only [Nat.cast_pow,ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val,Units.val_mk0]
        using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hr
    have hv := congrArg ZMod.val hh
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hpa] using hv

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma prime_field_positive_bounded_discrete_logs (p : ℕ) (hp : p.Prime) :
    ∃ g : ℕ,0 < g ∧ g < p ∧
      ∀ a : ℕ,0 < a → a < p → ∃ e : ℕ,e < p-1 ∧ g^e%p=a := by
  by_cases hp2 : p=2
  · subst p
    refine ⟨1,by decide,by decide,?_⟩
    intro a ha hap
    have ha1 : a=1 := by omega
    subst a
    exact ⟨0,by decide,by norm_num⟩
  · obtain ⟨g,hg,hall⟩ := prime_field_bounded_discrete_logs p hp
    have hp3 : 3 ≤ p := by have h2 := hp.two_le;omega
    have hpos : 0 < g := by
      by_contra hn
      have hg0 : g=0 := by omega
      obtain ⟨e,he,hpow⟩ := hall 2 (by decide) (by omega)
      rw [hg0] at hpow
      cases e with
      | zero => simp only [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < p)] at hpow;omega
      | succ e => simp only [zero_pow (Nat.succ_ne_zero e),Nat.zero_mod] at hpow;omega
    exact ⟨g,hpos,hg,hall⟩

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] generatorVerifier generatorValue boundedLeastValue Nat.find
lemma native_generatorVerifier : ComputableTidilyInPolyTime generatorVerifier encBits encBool := by
  have h1 := ComputableTidilyInPolyTime.unframe
  have hr := ComputableTidilyInPolyTime.unframe.comp h1
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hr)
  have hg := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have ha := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp h1)
  have he := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hguard := bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hp)
  have hout := bool_or.comp ((decide_eq' ha (const 0)).prod (binary_le' hp ha))
  have hpow := native_modularPower.comp (hp.prod (hg.prod he))
  have hvalid := bool_and' (binary_lt' he (binary_sub' hp (const 1))) (decide_eq' hpow ha)
  have hh := bool_and' hguard (bool_or.comp (hout.prod hvalid))
  exact hh.of_enc_eq (fun z => by unfold generatorVerifier;rfl)

lemma generatorVerifier_semantics (root v w : Word) :
    generatorVerifier (pairWord (pairWord root v) w)=true ↔
      (0 < ofBits (Turing.MultiTapeTM.dropFrame root) ∧
        ofBits (Turing.MultiTapeTM.dropFrame root) < ofBits (Turing.MultiTapeTM.unframe root)) ∧
      ((ofBits v=0 ∨ ofBits (Turing.MultiTapeTM.unframe root) ≤ ofBits v) ∨
        (ofBits w < ofBits (Turing.MultiTapeTM.unframe root)-1 ∧
          modularPower (ofBits (Turing.MultiTapeTM.dropFrame root)) (ofBits w)
            (ofBits (Turing.MultiTapeTM.unframe root))=ofBits v)) := by
  simp only [generatorVerifier,unframe_pairWord,dropFrame_pairWord,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

lemma generatorLanguage_code (x : Word) (g : ℕ) :
    generatorLanguage (Turing.MultiTapeTM.frame x++g.bits) ↔ GeneratorProperty (ofBits x) g := by
  simp only [generatorLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma generatorProperty_exists (p : ℕ) (hp : p.Prime) : ∃ g : ℕ,GeneratorProperty p g := by
  obtain ⟨g,hpos,hgp,hg⟩ := prime_field_positive_bounded_discrete_logs p hp
  refine ⟨g,hpos,hgp,?_⟩
  intro a ha hap
  obtain ⟨e,he,hpow⟩ := hg a ha hap
  exact ⟨e,he,by simpa only [modularPower_eq_pow_mod,max_eq_right hp.two_le] using hpow⟩
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] generatorVerifier generatorValue boundedLeastValue Nat.find

def generatorQuantifiedLanguage (root : Word) : Prop :=
  ∀ v : Word,v.length=root.length+1 →
    ∃ w : Word,w.length=(pairWord root v).length+1 ∧
      generatorVerifier (pairWord (pairWord root v) w)=true

lemma generator_root_bound (root : Word) :
    ofBits (Turing.MultiTapeTM.unframe root) < 2^(root.length+1) := by
  have hh : ofBits (Turing.MultiTapeTM.unframe root) < 2^(Turing.MultiTapeTM.unframe root).length := by
    simpa only [ofBits] using Nat.foldr_bit_lt (Turing.MultiTapeTM.unframe root)
  have hl := length_unframe_add_dropFrame_le root
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma generator_nested_bound (root v : Word) :
    ofBits (Turing.MultiTapeTM.unframe root) < 2^((pairWord root v).length+1) := by
  have hh := generator_root_bound root
  have hl := length_unframe_add_dropFrame_le (pairWord root v)
  rw [unframe_pairWord] at hl
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma generatorQuantifiedLanguage_eq : generatorQuantifiedLanguage=generatorLanguage := by
  funext root
  apply propext
  let p := ofBits (Turing.MultiTapeTM.unframe root)
  let g := ofBits (Turing.MultiTapeTM.dropFrame root)
  change (∀ v : Word,v.length=root.length+1 → ∃ w : Word,w.length=(pairWord root v).length+1 ∧
      generatorVerifier (pairWord (pairWord root v) w)=true) ↔ GeneratorProperty p g
  constructor
  · intro h
    let v0 := List.replicate (root.length+1) false
    obtain ⟨w0,hw0,hm0⟩ := h v0 (by simp [v0])
    have h0 := (generatorVerifier_semantics root v0 w0).mp hm0
    refine ⟨h0.1.1,h0.1.2,?_⟩
    intro a ha hap
    have haB : a < 2^(root.length+1) := hap.trans (generator_root_bound root)
    let v := lowBits (root.length+1) a
    have hv : ofBits v=a := by simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits haB
    obtain ⟨w,hw,hm⟩ := h v (length_lowBits _ _)
    have hmat := (generatorVerifier_semantics root v w).mp hm
    rw [hv] at hmat
    rcases hmat.2 with hbad|hgood
    · rcases hbad with hz|hpa
      · omega
      · exact (Nat.not_le_of_gt hap hpa).elim
    · exact ⟨ofBits w,hgood⟩
  · rintro ⟨hg0,hgp,hall⟩ v hv
    by_cases hout : ofBits v=0 ∨ p ≤ ofBits v
    · refine ⟨List.replicate ((pairWord root v).length+1) false,by simp,?_⟩
      exact (generatorVerifier_semantics root v _).mpr ⟨⟨hg0,hgp⟩,Or.inl hout⟩
    · have ha : 0 < ofBits v := by omega
      have hap : ofBits v < p := by omega
      obtain ⟨e,he,hpow⟩ := hall (ofBits v) ha hap
      have heB : e < 2^((pairWord root v).length+1) :=
        (by have hb := generator_nested_bound root v;omega)
      let w := lowBits ((pairWord root v).length+1) e
      have hw : ofBits w=e := by simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits heB
      refine ⟨w,length_lowBits _ _,?_⟩
      apply (generatorVerifier_semantics root v w).mpr
      rw [hw]
      exact ⟨⟨hg0,hgp⟩,Or.inr ⟨he,hpow⟩⟩

lemma generatorLanguage_in_ch : AtCHLevel 2 generatorLanguage := by
  have h0 : AtCHLevel 0 (fun z => generatorVerifier z=true) :=
    native_polynomial_simulation.2 generatorVerifier native_generatorVerifier.computableInPolyTime (fun _ => False)
  have h1 : AtCHLevel 1 (fun z => ∃ w : Word,w.length=polyBound 1 1 z.length ∧
      generatorVerifier (pairWord z w)=true) :=
    ⟨_,h0,(bounded_quantification_oracle_pp _ 1 1 (by decide)).1⟩
  have h2 : AtCHLevel 2 (fun root => ∀ v : Word,v.length=polyBound 1 1 root.length →
      ∃ w : Word,w.length=polyBound 1 1 (pairWord root v).length ∧
        generatorVerifier (pairWord (pairWord root v) w)=true) :=
    ⟨_,h1,(bounded_quantification_oracle_pp _ 1 1 (by decide)).2⟩
  rw [←generatorQuantifiedLanguage_eq]
  unfold generatorQuantifiedLanguage
  simpa only [polyBound,pow_one,one_mul] using h2

lemma generatorValue_graph_in_ch : AtCHLevel 10 (NaturalGraphLanguage generatorValue) := by
  simpa only [generatorValue] using generatorLanguage_in_ch.bounded_least_graph 1 1

lemma generatorValue_prime_spec (p : ℕ) (hp : p.Prime) :
    GeneratorProperty p (generatorValue p.bits) := by
  classical
  obtain ⟨g,hg⟩ := generatorProperty_exists p hp
  have hpB : p < 2^polyBound 1 1 p.bits.length := by
    have hh : p < 2^p.bits.length := by simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt p.bits
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by simp only [polyBound,pow_one,one_mul];omega))
  have hex : ∃ n : ℕ,n < 2^polyBound 1 1 p.bits.length ∧ generatorLanguage (Turing.MultiTapeTM.frame p.bits++n.bits) := by
    refine ⟨g,hg.2.1.trans hpB,?_⟩
    apply (generatorLanguage_code p.bits g).mpr
    simpa only [ofBits,Nat.foldr_bit_bits] using hg
  have hs := boundedLeastValue_witness_mem generatorLanguage 1 1 p.bits hex
  have hgen := (generatorLanguage_code p.bits (boundedLeastValue generatorLanguage 1 1 p.bits)).mp hs.2
  simpa only [ofBits,Nat.foldr_bit_bits,generatorValue] using hgen

lemma generatorValue_length (x : Word) : (generatorValue x).bits.length ≤ x.length+1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  simpa only [generatorValue,polyBound,pow_one,one_mul] using boundedLeastValue_lt generatorLanguage 1 1 x

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
attribute [local irreducible] generatorValue discreteLogValue discreteLogInput boundedLeastValue Nat.find

lemma small_prime_residue_oracles_proof :
    AtCHLevel 8 (NaturalGraphLanguage discreteLogValue) ∧
    AtCHLevel 10 (NaturalGraphLanguage generatorValue) ∧
    (∀ x : Word,(discreteLogValue x).bits.length ≤ x.length+1 ∧
      (generatorValue x).bits.length ≤ x.length+1) ∧
    ∀ p : ℕ,p.Prime →
      0 < generatorValue p.bits ∧ generatorValue p.bits < p ∧
      ∀ a : ℕ,0 < a → a < p →
        discreteLogValue (discreteLogInput p (generatorValue p.bits) a) < p-1 ∧
          (generatorValue p.bits)^(discreteLogValue (discreteLogInput p (generatorValue p.bits) a))%p=a := by
  refine ⟨discreteLogValue_graph_in_ch,generatorValue_graph_in_ch,?_,?_⟩
  · intro x
    exact ⟨discreteLogValue_length x,generatorValue_length x⟩
  · intro p hp
    have hg := generatorValue_prime_spec p hp
    refine ⟨hg.1,hg.2.1,?_⟩
    intro a ha hap
    obtain ⟨e,he,hpow⟩ := hg.2.2 a ha hap
    apply discreteLogValue_spec p (generatorValue p.bits) a hp.two_le
    exact ⟨e,he,by simpa only [modularPower_eq_pow_mod,max_eq_right hp.two_le] using hpow⟩

end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution :
    AtCHLevel 8 (NaturalGraphLanguage discreteLogValue) ∧
    AtCHLevel 10 (NaturalGraphLanguage generatorValue) ∧
    (∀ x : Word,(discreteLogValue x).bits.length ≤ x.length+1 ∧
      (generatorValue x).bits.length ≤ x.length+1) ∧
    ∀ p : ℕ,p.Prime →
      0 < generatorValue p.bits ∧ generatorValue p.bits < p ∧
      ∀ a : ℕ,0 < a → a < p →
        discreteLogValue (discreteLogInput p (generatorValue p.bits) a) < p-1 ∧
          (generatorValue p.bits)^(discreteLogValue (discreteLogInput p (generatorValue p.bits) a))%p=a := by
  exact small_prime_residue_oracles_proof
