-- Prove2me | solution 1 for Prove2MeGyarfasPlanarDegree.exact_spectrum_and_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:45:30.712256+00:00
-- url     : https://prove2.me/submissions/1060076c-1f12-48e1-a7f7-2b8205f02d60

import Definitions.hex_0a.hex_7e.Def_Prove2MeGyarfasPlanarDegree

open Prove2MeGyarfasPlanarDegree

open scoped BigOperators

namespace GyarfasPlanarAux

abbrev Pt := ℚ × ℚ

theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : ite c a b = b := if_neg h

def direction (p q : Pt) : Option ℚ :=
  if q.1=p.1 then none else some ((q.2-p.2)/(q.1-p.1))

def directions (P : Finset Pt) (p : Pt) : Finset (Option ℚ) :=
  (P.erase p).image (direction p)

def offAxis (i : ℕ) : Pt :=
  (1/((i : ℚ)+1),(i : ℚ)^2/((i : ℚ)+1))

def onAxis (s : ℤ) : Pt := (0,s)

def heights (k : ℕ) (odd : Bool) : Finset ℤ :=
  let common := insert (2*(k : ℤ)-3) (((Finset.range k).image Int.ofNat).erase 1)
  if odd then insert (-1) common else common

def configuration (k : ℕ) (odd : Bool) : Finset Pt :=
  ((Finset.range k).image offAxis) ∪ ((heights k odd).image onAxis)




def secant (i j : ℕ) : ℚ := 1-((i : ℚ)+1)*((j : ℚ)+1)
def axisSlope (i : ℕ) (s : ℤ) : ℚ := (i : ℚ)^2-((i : ℚ)+1)*(s : ℚ)

theorem off_fst_injective : Function.Injective (fun i => (offAxis i).1) := by
  intro i j h
  change 1/((i : ℚ)+1)=1/((j : ℚ)+1) at h
  have hi : (i : ℚ)+1≠0 := by positivity
  have hj : (j : ℚ)+1≠0 := by positivity
  field_simp at h
  exact_mod_cast (show (i : ℚ)=(j : ℚ) by linarith)

theorem off_injective : Function.Injective offAxis :=
  fun _ _ h => off_fst_injective (congrArg Prod.fst h)

theorem on_injective : Function.Injective onAxis := by
  intro i j h
  exact_mod_cast (show (i : ℚ)=(j : ℚ) from congrArg Prod.snd h)

theorem off_fst_ne (i : ℕ) : (offAxis i).1≠0 := by
  change 1/((i : ℚ)+1)≠0
  positivity

theorem off_ne_on (i : ℕ) (s : ℤ) : offAxis i≠onAxis s := fun e =>
  off_fst_ne i (congrArg Prod.fst e)

theorem direction_swap (p q : Pt) : direction p q=direction q p := by
  by_cases h : q.1=p.1
  · simp [direction,h]
  · simp only [direction,ite_eq_right h,ite_eq_right (Ne.symm h),Option.some.injEq]
    apply (div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr (Ne.symm h))).mpr
    ring

theorem off_secant {i j : ℕ} (h : j≠i) : direction (offAxis i) (offAxis j)=some (secant i j) := by
  have ne : (offAxis j).1≠(offAxis i).1 := fun e => h (off_fst_injective e)
  rw [direction,ite_eq_right ne,Option.some.injEq]
  apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
  dsimp [offAxis,secant]
  have hi : (i : ℚ)+1≠0 := by positivity
  have hj : (j : ℚ)+1≠0 := by positivity
  field_simp
  ring

theorem axis_secant (i : ℕ) (s : ℤ) : direction (onAxis s) (offAxis i)=some (axisSlope i s) := by
  have ne : (offAxis i).1≠(onAxis s).1 := off_fst_ne i
  rw [direction,ite_eq_right ne,Option.some.injEq]
  apply (div_eq_iff (sub_ne_zero.mpr (off_fst_ne i))).mpr
  dsimp [offAxis,onAxis,axisSlope]
  have hi : (i : ℚ)+1≠0 := by positivity
  field_simp
  ring

theorem off_secant_injective (i : ℕ) : Function.Injective (secant i) := by
  intro j l h
  have hi : (i : ℚ)+1≠0 := by positivity
  have eq : ((i : ℚ)+1)*((j : ℚ)+1)=((i : ℚ)+1)*((l : ℚ)+1) := by
    unfold secant at h
    linarith
  have hh := mul_left_cancel₀ hi eq
  exact_mod_cast (show (j : ℚ)=(l : ℚ) by linarith)

theorem at_off_axis_injective (i : ℕ) : Function.Injective (axisSlope i) := by
  intro s t h
  have hi : (i : ℚ)+1≠0 := by positivity
  have eq : ((i : ℚ)+1)*(s : ℚ)=((i : ℚ)+1)*(t : ℚ) := by
    unfold axisSlope at h
    linarith
  exact_mod_cast mul_left_cancel₀ hi eq

theorem shared_intercept (i j : ℕ) (s : ℤ) :
    secant i j=axisSlope i s ↔ s=(i : ℤ)+j := by
  have hp : (i : ℚ)+1≠0 := by positivity
  have form : secant i j-axisSlope i s=((i : ℚ)+1)*((s : ℚ)-(i : ℚ)-j) := by
    unfold secant axisSlope
    ring
  rw [←sub_eq_zero,form,mul_eq_zero,or_iff_right hp]
  constructor
  · intro h
    exact_mod_cast (show (s : ℚ)=i+j by linarith)
  · intro h
    exact_mod_cast (show s-(i : ℤ)-j=0 by omega)

theorem axis_collisions (s : ℤ) (i j : ℕ) :
    axisSlope i s=axisSlope j s ↔ i=j ∨ s=(i : ℤ)+j := by
  have form : axisSlope i s-axisSlope j s=((i : ℚ)-j)*((i : ℚ)+j-s) := by
    unfold axisSlope
    ring
  rw [←sub_eq_zero,form,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h.symm)
  · rintro (h|h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h.symm)




def slotHeight (k i : ℕ) : ℤ := if i=1 then 2*(k : ℤ)-3 else if i=k then -1 else i

theorem heights_mem (k : ℕ) (odd : Bool) (s : ℤ) :
    s∈heights k odd ↔ s=2*(k : ℤ)-3 ∨ (s ≠ 1 ∧ 0 ≤ s ∧ s < (k : ℤ)) ∨ (odd=true ∧ s= -1) := by
  have ints : s∈(Finset.range k).image Int.ofNat ↔ 0≤ s ∧ s<k := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_range.mp hj
      change 0≤ (j : ℤ) ∧ (j : ℤ)<k
      omega
    · intro h
      exact Finset.mem_image.mpr ⟨s.toNat,Finset.mem_range.mpr (by omega),by change (s.toNat : ℤ)=s; omega⟩
  cases odd
  · simp [heights,ints]
  · simp [heights,ints]
    tauto

theorem slot_injective {k : ℕ} (hk : 8≤ k) (odd : Bool) {i j : ℕ}
    (hi : i<k+odd.toNat) (hj : j<k+odd.toNat) (h : slotHeight k i=slotHeight k j) : i=j := by
  unfold slotHeight at h
  cases odd <;> simp only [Bool.toNat_false,Bool.toNat_true] at hi hj <;> split_ifs at h <;> omega

theorem heights_as_slots {k : ℕ} (hk : 8≤ k) (odd : Bool) :
    heights k odd=(Finset.range (k+odd.toNat)).image (slotHeight k) := by
  ext s
  rw [heights_mem,Finset.mem_image]
  constructor
  · rintro (rfl|⟨hs,h₀,hk'⟩|⟨rfl,rfl⟩)
    · exact ⟨1,Finset.mem_range.mpr (by omega),by simp [slotHeight]⟩
    · refine ⟨s.toNat,Finset.mem_range.mpr (by omega),?_⟩
      have h₁ : s.toNat≠1 := by omega
      have h₂ : s.toNat≠k := by omega
      simpa [slotHeight,h₁,h₂] using (show (s.toNat : ℤ)=s by omega)
    · exact ⟨k,by simp,by simp [slotHeight,show k≠1 by omega]⟩
  · rintro ⟨i,hi,rfl⟩
    have hi' := Finset.mem_range.mp hi
    by_cases h₁ : i=1
    · exact Or.inl (by simp [slotHeight,h₁])
    by_cases h₂ : i=k
    · have he : odd=true := by
        cases odd
        · simp [h₂] at hi'
        · rfl
      exact Or.inr (Or.inr ⟨he,by simp only [slotHeight,ite_eq_right h₁,ite_eq_left h₂]⟩)
    · apply Or.inr (Or.inl ?_)
      simp only [slotHeight,ite_eq_right h₁,ite_eq_right h₂]
      cases odd <;> simp at hi' <;> omega

theorem heights_card {k : ℕ} (hk : 8≤ k) (odd : Bool) : (heights k odd).card=k+odd.toNat := by
  rw [heights_as_slots hk,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj eq
  exact slot_injective hk odd (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq

theorem configuration_card {k : ℕ} (hk : 8≤ k) (odd : Bool) :
    (configuration k odd).card=2*k+odd.toNat := by
  have dis : Disjoint ((Finset.range k).image offAxis) ((heights k odd).image onAxis) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s,_,eq⟩ := Finset.mem_image.mp hs
    exact off_ne_on i s eq.symm
  rw [configuration,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ off_injective,
    Finset.card_image_of_injective _ on_injective,Finset.card_range,heights_card hk]
  omega




def offValues (k : ℕ) (odd : Bool) (i : ℕ) : Finset ℚ :=
  (((Finset.range k).erase i).image (secant i)) ∪ ((heights k odd).image (axisSlope i))

theorem off_directions (k : ℕ) (odd : Bool) (i : ℕ) :
    directions (configuration k odd) (offAxis i)=(offValues k odd i).image some := by
  ext d
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ne,pt⟩ := Finset.mem_erase.mp hp
    rcases Finset.mem_union.mp pt with m|m
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
      have hji : j≠i := fun e => ne (congrArg offAxis e)
      rw [off_secant hji]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hji,hj⟩)))
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp m
      rw [direction_swap,axis_secant]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  · intro h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hm with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ne,hk⟩ := Finset.mem_erase.mp hj
      apply Finset.mem_image.mpr
      exact ⟨offAxis j,Finset.mem_erase.mpr ⟨fun e => ne (off_injective e),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)⟩,off_secant ne⟩
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_image.mpr
      refine ⟨onAxis s,Finset.mem_erase.mpr ⟨(off_ne_on i s).symm,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)⟩,?_⟩
      rw [direction_swap,axis_secant]

def axisValues (k : ℕ) (s : ℤ) := (Finset.range k).image (fun i => axisSlope i s)

theorem axis_directions {k : ℕ} (hk : 8≤ k) (odd : Bool) (s : ℤ) :
    directions (configuration k odd) (onAxis s)=insert none ((axisValues k s).image some) := by
  have other : ∃ t∈heights k odd, t≠s := by
    by_cases z : s=0
    · exact ⟨2,(heights_mem ..).mpr (Or.inr (Or.inl ⟨by decide,by decide,by omega⟩)),by omega⟩
    · exact ⟨0,(heights_mem ..).mpr (Or.inr (Or.inl ⟨by decide,by decide,by omega⟩)),Ne.symm z⟩
  ext d
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp (Finset.mem_erase.mp hp).2 with m|m
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
      rw [axis_secant]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi))
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
      simp [direction,onAxis]
  · intro hd
    rcases Finset.mem_insert.mp hd with rfl|hm
    · obtain ⟨t,ht,ne⟩ := other
      refine Finset.mem_image.mpr ⟨onAxis t,Finset.mem_erase.mpr ⟨fun e => ne (on_injective e),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩,?_⟩
      simp [direction,onAxis]
    · obtain ⟨m,member,value⟩ := Finset.mem_image.mp hm
      change m∈(Finset.range k).image (fun i => axisSlope i s) at member
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp member
      exact Finset.mem_image.mpr ⟨offAxis i,Finset.mem_erase.mpr ⟨off_ne_on i s,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩,
        (axis_secant i s).trans ((congrArg some eq).trans value)⟩

theorem axis_degree_eq {k : ℕ} (hk : 8≤ k) (odd : Bool) (s : ℤ) :
    (directions (configuration k odd) (onAxis s)).card=(axisValues k s).card+1 := by
  rw [axis_directions hk,Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective ℚ)]

def merged (k : ℕ) (odd : Bool) (i : ℕ) : Finset ℕ :=
  ((Finset.range k).erase i).filter (fun j => (i : ℤ)+j∈heights k odd)

theorem off_overlap (k : ℕ) (odd : Bool) (i : ℕ) :
    (((Finset.range k).erase i).image (secant i)) ∩ ((heights k odd).image (axisSlope i))=
      (merged k odd i).image (secant i) := by
  ext m
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp hb
    have es := (shared_intercept i j s).mp eq.symm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,es ▸ hs⟩)
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image.mpr
      ⟨(i : ℤ)+j,hs,((shared_intercept ..).mpr rfl).symm⟩⟩

theorem off_degree_sum {k i : ℕ} (hk : 8≤ k) (hi : i<k) (odd : Bool) :
    (directions (configuration k odd) (offAxis i)).card + (merged k odd i).card =
      (k-1)+(k+odd.toNat) := by
  rw [off_directions,Finset.card_image_of_injective _ (Option.some_injective ℚ)]
  have h := Finset.card_union_add_card_inter (((Finset.range k).erase i).image (secant i))
    ((heights k odd).image (axisSlope i))
  rw [off_overlap,Finset.card_image_of_injective _ (off_secant_injective i),
    Finset.card_image_of_injective _ (off_secant_injective i),
    Finset.card_image_of_injective _ (at_off_axis_injective i),
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi),Finset.card_range,heights_card hk] at h
  exact h




private def initial (k i : ℕ) := (Finset.range (k-i)).erase i
private def afterRemoval (k i : ℕ) :=
  if i≤ 1 then (initial k i).erase (1-i) else initial k i
private def extraPair (k i : ℕ) : Finset ℕ :=
  if k-2 ≤ i then {2*k-3-i} else ∅

private theorem merged_eq {k i : ℕ} (hk : 8 ≤ k) (hi : i<k) (odd : Bool) :
    merged k odd i=afterRemoval k i ∪ extraPair k i := by
  ext j
  simp only [merged,Finset.mem_filter,Finset.mem_erase,Finset.mem_range,heights_mem,
    Finset.mem_union,afterRemoval,initial,extraPair]
  split_ifs <;> simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_singleton,Finset.notMem_empty,
    or_false] <;> omega

private theorem initial_card {k i : ℕ} (hi : i<k) :
    (initial k i).card=k-i-(if i ≤ (k-1)/2 then 1 else 0) := by
  unfold initial
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
  · rw [Finset.erase_eq_of_notMem (by simp; omega),Finset.card_range,Nat.sub_zero]

private theorem removed_card {k i : ℕ} (hk : 8 ≤ k) :
    (afterRemoval k i).card=(initial k i).card-(if i≤ 1 then 1 else 0) := by
  unfold afterRemoval
  split_ifs with h
  · apply Finset.card_erase_of_mem
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
  · omega

private theorem extra_disjoint {k i : ℕ} (hk : 8 ≤ k) (hi : i<k) :
    Disjoint (afterRemoval k i) (extraPair k i) := by
  apply Finset.disjoint_left.mpr
  intro j hj he
  have base : j∈initial k i := by
    unfold afterRemoval at hj
    split at hj
    · exact (Finset.mem_erase.mp hj).2
    · exact hj
  have low : j<k-i := Finset.mem_range.mp (Finset.mem_erase.mp base).2
  unfold extraPair at he
  split at he
  · have eq := Finset.mem_singleton.mp he
    omega
  · exact Finset.notMem_empty _ he

theorem merged_count {k i : ℕ} (hk : 8 ≤ k) (hi : i<k) (odd : Bool) :
    (merged k odd i).card=k-i-(if i ≤ (k-1)/2 then 1 else 0)-
      (if i≤ 1 then 1 else 0)+(if k-2 ≤ i then 1 else 0) := by
  have extra : (extraPair k i).card=(if k-2 ≤ i then 1 else 0) := by
    unfold extraPair
    by_cases h : k-2 ≤ i <;> simp [h]
  rw [merged_eq hk hi,Finset.card_union_of_disjoint (extra_disjoint hk hi),
    removed_card hk,initial_card hi,extra]

def offDegree (k : ℕ) (odd : Bool) (i : ℕ) :=
  k+odd.toNat-1+i+(if i ≤ (k-1)/2 then 1 else 0)+(if i≤ 1 then 1 else 0)-
    (if k-2 ≤ i then 1 else 0)

theorem off_degree {k i : ℕ} (hk : 8 ≤ k) (hi : i<k) (odd : Bool) :
    (directions (configuration k odd) (offAxis i)).card=offDegree k odd i := by
  have h := off_degree_sum hk hi odd
  rw [merged_count hk hi] at h
  unfold offDegree
  split_ifs at h ⊢ <;> omega




private def representatives (k a : ℕ) := Finset.range (a/2+1) ∪ Finset.Ico (a+1) k

private theorem rep_mem (k a i : ℕ) : i ∈ representatives k a ↔ i < a / 2 + 1 ∨ (a + 1 ≤ i ∧ i < k) := by
  simp [representatives]

private theorem below_axis_values {k a : ℕ} (ha : a<k) :
    axisValues k a=(representatives k a).image (fun i => axisSlope i a) := by
  ext m
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    have hi' := Finset.mem_range.mp hi
    by_cases good : i∈representatives k a
    · exact Finset.mem_image_of_mem _ good
    · have bad := (rep_mem k a i).not.mp good
      refine Finset.mem_image.mpr ⟨a-i,(rep_mem ..).mpr (Or.inl (by omega)),?_⟩
      exact (axis_collisions ..).mpr (Or.inr (by omega))
  · intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    have h := (rep_mem ..).mp hi
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

theorem axis_value_count_low {k a : ℕ} (ha : a<k) :
    (axisValues k a).card=k-(a+1)/2 := by
  have inj : Set.InjOn (fun i => axisSlope i a) (↑(representatives k a) : Set ℕ) := by
    intro i hi j hj eq
    have h₁ := (rep_mem ..).mp hi
    have h₂ := (rep_mem ..).mp hj
    rcases (axis_collisions ..).mp eq with same|sum <;> omega
  have dis : Disjoint (Finset.range (a/2+1)) (Finset.Ico (a+1) k) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have := Finset.mem_range.mp h₁
    have := Finset.mem_Ico.mp h₂
    omega
  rw [below_axis_values ha,Finset.card_image_of_injOn inj,representatives,Finset.card_union_of_disjoint dis,
    Finset.card_range,Nat.card_Ico]
  omega

theorem axis_value_count_extra (k : ℕ) : (axisValues k (-1)).card=k := by
  rw [axisValues,Finset.card_image_of_injOn,Finset.card_range]
  intro i _ j _ eq
  rcases (axis_collisions ..).mp eq with h|h <;> omega

theorem axis_value_count_high {k : ℕ} (hk : 8≤ k) : (axisValues k (2*(k : ℤ)-3)).card=k-1 := by
  let slope (i : ℕ) := axisSlope i (2*(k : ℤ)-3)
  have eq : axisValues k (2*(k : ℤ)-3)=(Finset.range (k-1)).image slope := by
    ext m
    constructor
    · intro hm
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      have hi' := Finset.mem_range.mp hi
      by_cases h : i<k-1
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)
      · exact Finset.mem_image.mpr ⟨k-2,Finset.mem_range.mpr (by omega),
          (axis_collisions ..).mpr (Or.inr (by omega))⟩
    · intro hm
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      have := Finset.mem_range.mp hi
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  rw [eq,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases (axis_collisions ..).mp he with h|h <;> omega

def axisDegree (k i : ℕ) := if i=k then k+1 else k+1-(i+1)/2

theorem axis_degree {k i : ℕ} (hk : 8≤ k) (odd : Bool) (hi : i<k+odd.toNat) :
    (directions (configuration k odd) (onAxis (slotHeight k i))).card=axisDegree k i := by
  rw [axis_degree_eq hk]
  by_cases one : i=1
  · subst i
    rw [slotHeight,ite_eq_left rfl,axis_value_count_high hk]
    unfold axisDegree
    split <;> omega
  by_cases last : i=k
  · rw [slotHeight,ite_eq_right one,ite_eq_left last,axis_value_count_extra,axisDegree,ite_eq_left last]
  · have low : i<k := by cases odd <;> simp at hi <;> omega
    rw [slotHeight,ite_eq_right one,ite_eq_right last,axis_value_count_low low,axisDegree,ite_eq_right last]
    omega




def labelPoint (k t : ℕ) := if t<k then offAxis t else onAxis (slotHeight k (t-k))

def labelDegree (k : ℕ) (odd : Bool) (t : ℕ) :=
  if t<k then offDegree k odd t else axisDegree k (t-k)

theorem configuration_labels {k : ℕ} (hk : 8≤ k) (odd : Bool) :
    configuration k odd=(Finset.range (2*k+odd.toNat)).image (labelPoint k) := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with off|axis
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp off
      have h := Finset.mem_range.mp hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by simp [labelPoint,h]⟩
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp axis
      rw [heights_as_slots hk] at hs
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
      have h := Finset.mem_range.mp hj
      exact Finset.mem_image.mpr ⟨k+j,Finset.mem_range.mpr (by omega),
        by simp [labelPoint,show ¬k+j<k by omega]⟩
  · intro hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    have hn := Finset.mem_range.mp ht
    by_cases low : t<k
    · rw [labelPoint,ite_eq_left low]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr low))
    · rw [labelPoint,ite_eq_right low]
      apply Finset.mem_union_right
      apply Finset.mem_image_of_mem
      rw [heights_as_slots hk]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

theorem label_degree {k t : ℕ} (hk : 8≤ k) (odd : Bool) (ht : t<2*k+odd.toNat) :
    (directions (configuration k odd) (labelPoint k t)).card=labelDegree k odd t := by
  by_cases low : t<k
  · simpa only [labelPoint,labelDegree,ite_eq_left low] using off_degree hk low odd
  · simpa only [labelPoint,labelDegree,ite_eq_right low] using
      axis_degree (i := t-k) hk odd (by omega)

theorem label_injective {k i j : ℕ} (hk : 8≤ k) (odd : Bool)
    (hi : i<2*k+odd.toNat) (hj : j<2*k+odd.toNat) (eq : labelPoint k i=labelPoint k j) : i=j := by
  by_cases o : i<k <;> by_cases p : j<k
  · exact off_injective (by simpa only [labelPoint,ite_eq_left o,ite_eq_left p] using eq)
  · exact False.elim (off_ne_on i _ (by simpa only [labelPoint,ite_eq_left o,ite_eq_right p] using eq))
  · exact False.elim (off_ne_on j _ (by simpa only [labelPoint,ite_eq_right o,ite_eq_left p] using eq.symm))
  · have es := on_injective (by simpa only [labelPoint,ite_eq_right o,ite_eq_right p] using eq)
    have d := slot_injective hk odd (i := i-k) (j := j-k) (by omega) (by omega) es
    omega


def rationalMultiplicity (P : Finset Pt) (d : ℕ) :=
  (P.filter (fun p => (directions P p).card=d)).card



theorem off_two_apart {k i j : ℕ} (hk : 8≤ k) (odd : Bool) (apart : i+2≤ j) (hj : j<k) :
    offDegree k odd i<offDegree k odd j := by
  unfold offDegree
  split_ifs <;> omega

theorem mixed_equality {k i j : ℕ} (hk : 8≤ k) (odd : Bool) (hi : i<k)
    (hj : j<k+odd.toNat) (eq : offDegree k odd i=axisDegree k j) :
    i=0 ∧ j=0 ∧ odd=false := by
  unfold offDegree axisDegree at eq
  cases odd <;> simp only [Bool.toNat_false,Bool.toNat_true] at eq hj <;>
    split_ifs at eq <;> simp <;> omega

private theorem axis_three {k i j l : ℕ} (hk : 8≤ k) (odd : Bool)
    (ij : i<j) (jl : j<l) (hl : l<k+odd.toNat)
    (h₁ : axisDegree k i=axisDegree k j) (h₂ : axisDegree k j=axisDegree k l) : False := by
  unfold axisDegree at h₁ h₂
  cases odd <;> simp only [Bool.toNat_false,Bool.toNat_true] at hl <;>
    split_ifs at h₁ h₂ <;> omega

theorem no_three_labels {k a b c : ℕ} (hk : 8≤ k) (odd : Bool)
    (ab : a<b) (bc : b<c) (hc : c<2*k+odd.toNat)
    (h₁ : labelDegree k odd a=labelDegree k odd b)
    (h₂ : labelDegree k odd b=labelDegree k odd c) : False := by
  by_cases lowB : b<k
  · have lowA : a<k := by omega
    have h := h₁.trans h₂
    by_cases lowC : c<k
    · have lt := off_two_apart hk odd (i := a) (j := c) (by omega) lowC
      exact lt.ne (by simpa [labelDegree,lowA,lowC] using h)
    · have cBound : c-k<k+odd.toNat := by omega
      have x := mixed_equality hk odd lowA cBound (by simpa [labelDegree,lowA,lowC] using h)
      have y := mixed_equality hk odd lowB cBound (by simpa [labelDegree,lowB,lowC] using h₂)
      omega
  · have highC : ¬c<k := by omega
    have bBound : b-k<k+odd.toNat := by omega
    have cBound : c-k<k+odd.toNat := by omega
    by_cases lowA : a<k
    · have h := h₁.trans h₂
      have x := mixed_equality hk odd lowA bBound (by simpa [labelDegree,lowA,lowB] using h₁)
      have y := mixed_equality hk odd lowA cBound (by simpa [labelDegree,lowA,highC] using h)
      omega
    · exact axis_three hk odd (i := a-k) (j := b-k) (l := c-k) (by omega) (by omega) cBound
        (by simpa [labelDegree,lowA,lowB] using h₁) (by simpa [labelDegree,lowB,highC] using h₂)

private theorem any_three_labels {k a b c : ℕ} (hk : 8≤ k) (odd : Bool)
    (ha : a<2*k+odd.toNat) (hb : b<2*k+odd.toNat) (hc : c<2*k+odd.toNat)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (eq₁ : labelDegree k odd a=labelDegree k odd b)
    (eq₂ : labelDegree k odd b=labelDegree k odd c) : False := by
  have h := eq₁.trans eq₂
  rcases lt_or_gt_of_ne hab with ab|ba <;> rcases lt_or_gt_of_ne hac with ac|ca <;>
    rcases lt_or_gt_of_ne hbc with bc|cb
  all_goals first
    | exact no_three_labels hk odd ab bc hc eq₁ eq₂
    | exact no_three_labels hk odd ac cb hb h eq₂.symm
    | exact no_three_labels hk odd ba ac hc eq₁.symm h
    | exact no_three_labels hk odd bc ca ha eq₂ h.symm
    | exact no_three_labels hk odd ca ab hb h.symm eq₁
    | exact no_three_labels hk odd cb ba ha eq₂.symm eq₁.symm

theorem uniform_multiplicity {k : ℕ} (hk : 8≤ k) (odd : Bool) (d : ℕ) :
    rationalMultiplicity (configuration k odd) d≤ 2 := by
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := Finset.two_lt_card_iff.mp h
  have index {x} (hx : x∈(configuration k odd).filter (fun x => (directions (configuration k odd) x).card=d)) :
      ∃ i, i<2*k+odd.toNat ∧ labelPoint k i=x ∧ labelDegree k odd i=d := by
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
    rw [configuration_labels hk] at mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have bound := Finset.mem_range.mp hi
    exact ⟨i,bound,rfl,(label_degree hk odd bound).symm.trans eq⟩
  obtain ⟨i,hi,rfl,di⟩ := index hp
  obtain ⟨j,hj,rfl,dj⟩ := index hq
  obtain ⟨l,hl,rfl,dl⟩ := index hr
  exact any_three_labels hk odd hi hj hl (fun h => pq (congrArg _ h)) (fun h => pr (congrArg _ h))
    (fun h => qr (congrArg _ h)) (di.trans dj.symm) (dj.trans dl.symm)

private theorem discrete_intermediate (f : ℕ → ℕ) (t d : ℕ)
    (step : ∀ i < t, f (i+1) ≤ f i+1) (lo : f 0 ≤ d) (hi : d ≤ f t) :
    ∃ i ≤ t, f i=d := by
  induction t with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases h : d ≤ f t
    · obtain ⟨i,hit,eq⟩ := ih (fun i hi => step i (by omega)) h
      exact ⟨i,by omega,eq⟩
    · have inc := step t (by omega)
      exact ⟨t+1,by omega,by omega⟩

private theorem off_bounds {k i : ℕ} (hk : 8 ≤ k) (hi : i<k) (odd : Bool) :
    k+odd.toNat+1 ≤ offDegree k odd i ∧ offDegree k odd i ≤ 2*k+odd.toNat-3 := by
  unfold offDegree
  split_ifs <;> omega

private theorem off_attains {k d : ℕ} (hk : 8 ≤ k) (odd : Bool)
    (lo : k+odd.toNat+1 ≤ d) (hi : d ≤ 2*k+odd.toNat-3) :
    ∃ i<k, offDegree k odd i=d := by
  have step (i : ℕ) (_ : i<k-1) : offDegree k odd (i+1) ≤ offDegree k odd i+1 := by
    unfold offDegree
    split_ifs <;> omega
  have first : offDegree k odd 0 ≤ d := by unfold offDegree; split_ifs <;> omega
  have last : d ≤ offDegree k odd (k-1) := by unfold offDegree; split_ifs <;> omega
  obtain ⟨i,hit,eq⟩ := discrete_intermediate _ (k-1) d step first last
  exact ⟨i,by omega,eq⟩

private theorem axis_attains {k d : ℕ} (hk : 8 ≤ k)
    (lo : k+1-k/2 ≤ d) (hi : d ≤ k+1) : ∃ i<k, axisDegree k i=d := by
  by_cases top : d=k+1
  · exact ⟨0,by omega,by simp [axisDegree,show (0:ℕ)≠k by omega,top]⟩
  · let i := 2*(k+1-d)-1
    have hit : i<k := by dsimp [i]; omega
    refine ⟨i,hit,?_⟩
    rw [axisDegree,ite_eq_right (by omega)]
    dsimp [i]; omega

theorem spectrum_interval {k : ℕ} (hk : 8 ≤ k) (odd : Bool) :
    (Finset.range (2*k+odd.toNat)).image (labelDegree k odd) = Finset.Icc (k+1-k/2) (2*k+odd.toNat-3) := by
  have e : odd.toNat ≤ 1 := by cases odd <;> decide
  ext d
  constructor
  · intro hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    have h := Finset.mem_range.mp ht
    apply Finset.mem_Icc.mpr
    by_cases low : t<k
    · rw [labelDegree,ite_eq_left low]
      obtain ⟨a,b⟩ := off_bounds hk low odd
      exact ⟨by omega,b⟩
    · rw [labelDegree,ite_eq_right low,axisDegree]
      split_ifs <;> omega
  · intro hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    by_cases h : d ≤ k+1
    · obtain ⟨i,hit,eq⟩ := axis_attains hk lo h
      exact Finset.mem_image.mpr ⟨k+i,Finset.mem_range.mpr (by omega),
        by simpa [labelDegree,show ¬k+i<k by omega] using eq⟩
    · obtain ⟨i,hit,eq⟩ := off_attains hk odd (by omega) hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by simpa [labelDegree,hit] using eq⟩


end GyarfasPlanarAux

namespace GyarfasPlanarAux

def locus (p : Pt) : Option ℚ → Set Pt
  | none => {z | z.1=p.1}
  | some m => {z | z.2-p.2=m*(z.1-p.1)}

theorem locus_injective (p : Pt) : Function.Injective (locus p) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have e := (Set.ext_iff.mp h (p.1,p.2+1)).mp (show (p.1,p.2+1)∈locus p none from rfl)
      simp [locus] at e
  | some a =>
    cases b with
    | none =>
      have e := (Set.ext_iff.mp h (p.1,p.2+1)).mpr (show (p.1,p.2+1)∈locus p none from rfl)
      simp [locus] at e
    | some b =>
      have e := (Set.ext_iff.mp h (p.1+1,p.2+a)).mp (by simp [locus])
      simpa [locus] using congrArg some (show a=b by simpa [locus] using e)

theorem line_eq_locus {p q : Pt} (hne : q ≠ p) : line p q = locus p (direction p q) := by
  ext z
  simp only [line, det, Set.mem_setOf_eq, direction]
  by_cases hx : q.1 = p.1
  · rw [if_pos hx]
    have hy : q.2-p.2≠0 := sub_ne_zero.mpr (fun e => hne (Prod.ext hx e))
    simp only [locus, Set.mem_setOf_eq, hx, sub_self, zero_mul, zero_sub, neg_eq_zero,
      mul_eq_zero, hy, false_or, sub_eq_zero]
  · rw [if_neg hx]
    have dx : q.1-p.1≠0 := sub_ne_zero.mpr hx
    simp only [locus, Set.mem_setOf_eq]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

theorem degree_eq (S : Finset Pt) (p : Pt) : degree S p = (directions S p).card := by
  classical
  have hset : (line p) '' {q : Pt | q ∈ S ∧ q ≠ p} = ↑((directions S p).image (locus p)) := by
    ext L
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, directions, Finset.mem_coe,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
      exact ⟨direction p q, ⟨q, ⟨hne, hq⟩, rfl⟩, (line_eq_locus hne).symm⟩
    · rintro ⟨d, ⟨q, ⟨hne, hq⟩, rfl⟩, rfl⟩
      exact ⟨q, ⟨hq, hne⟩, line_eq_locus hne⟩
  unfold degree
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (locus_injective p)]

theorem mult_eq (S : Finset Pt) (d : ℕ) : Prove2MeGyarfasPlanarDegree.multiplicity S d = rationalMultiplicity S d := by
  classical
  unfold Prove2MeGyarfasPlanarDegree.multiplicity rationalMultiplicity
  congr 1
  ext p
  simp only [Finset.mem_filter, degree_eq]

end GyarfasPlanarAux

open GyarfasPlanarAux in
theorem solution (n : ℕ) (_hn : 16 ≤ n) :
    let k := n/2
    let e := n%2
    ∃ S : Finset (ℚ×ℚ), S.card=n ∧ Noncollinear S ∧
      (∀ d : ℕ, multiplicity S d ≤ 2) ∧ (∃ d : ℕ, multiplicity S d=2) ∧
      {d : ℕ | ∃ p ∈ S, degree S p=d} = Set.Icc (k+1-k/2) (2*k+e-3) := by
  intro k e
  let odd := decide (n%2=1)
  have hk : 8 ≤ k := by omega
  have parity : odd.toNat = e := by
    by_cases h : n%2=1
    · simp [odd, h, e]
    · simp [odd, h, e]; omega
  have size : 2*k+odd.toNat = n := by rw [parity]; omega
  have upper : ∀ d : ℕ, multiplicity (configuration k odd) d ≤ 2 := fun d => by
    rw [mult_eq]; exact uniform_multiplicity hk odd d
  refine ⟨configuration k odd, (configuration_card hk odd).trans size, ?_, upper, ?_, ?_⟩
  · have mem0 : onAxis 0 ∈ configuration k odd :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _
        ((heights_mem ..).mpr (Or.inr (Or.inl ⟨by decide, by decide, by omega⟩))))
    have mem2 : onAxis 2 ∈ configuration k odd :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _
        ((heights_mem ..).mpr (Or.inr (Or.inl ⟨by decide, by decide, by omega⟩))))
    have memA : offAxis 0 ∈ configuration k odd :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    refine ⟨onAxis 0, mem0, onAxis 2, mem2, offAxis 0, memA, ?_⟩
    simp [det, onAxis, offAxis]
  · refine ⟨k+1, le_antisymm (upper _) ?_⟩
    rw [mult_eq]
    let t₂ := if odd then 2*k else 0
    have ht₁ : k < 2*k+odd.toNat := by omega
    have ht₂ : t₂ < 2*k+odd.toNat := by
      cases h : odd <;> simp [t₂, h] <;> omega
    have hne : k ≠ t₂ := by cases h : odd <;> simp [t₂, h] <;> omega
    have d₁ : labelDegree k odd k = k+1 := by
      simp [labelDegree, axisDegree, show k ≠ 0 by omega]
    have d₂ : labelDegree k odd t₂ = k+1 := by
      have ho : odd = false ∨ odd = true := by cases odd <;> simp
      rcases ho with h | h
      · have h0 : t₂ = 0 := by simp [t₂, h]
        rw [h0]
        simp only [labelDegree, if_pos (show 0<k by omega), offDegree, h, Bool.toNat_false]
        split_ifs <;> omega
      · have h0 : t₂ = 2*k := by simp [t₂, h]
        rw [h0]
        simp only [labelDegree, if_neg (show ¬ 2*k<k by omega), axisDegree, show 2*k-k=k by omega]
        simp
    have mem (t : ℕ) (ht : t < 2*k+odd.toNat) : labelPoint k t ∈ configuration k odd := by
      rw [configuration_labels hk odd]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
    have sub : ({labelPoint k k, labelPoint k t₂} : Finset Pt) ⊆
        (configuration k odd).filter (fun p => (directions (configuration k odd) p).card = k+1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨mem _ ht₁, (label_degree hk odd ht₁).trans d₁⟩
      · obtain rfl := Finset.mem_singleton.mp hz
        exact Finset.mem_filter.mpr ⟨mem _ ht₂, (label_degree hk odd ht₂).trans d₂⟩
    have c := Finset.card_le_card sub
    rw [Finset.card_pair (fun h => hne (label_injective hk odd ht₁ ht₂ h))] at c
    exact c
  · have hI := spectrum_interval hk odd
    rw [parity] at hI
    have : (2*k+e-3) = 2*k+e-3 := rfl
    ext d
    simp only [Set.mem_setOf_eq]
    rw [← Finset.coe_Icc, ← hI]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [configuration_labels hk odd] at hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have ht' := Finset.mem_range.mp ht
      rw [parity] at ht'
      refine ⟨t, ht', ?_⟩
      rw [degree_eq, label_degree hk odd (by rw [parity]; exact ht')]
    · rintro ⟨t, ht, rfl⟩
      have ht' : t < 2*k+odd.toNat := by rw [parity]; exact ht
      refine ⟨labelPoint k t, ?_, ?_⟩
      · rw [configuration_labels hk odd]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht')
      · rw [degree_eq, label_degree hk odd ht']
