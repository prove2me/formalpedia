-- Prove2me | solution 1 for Tile.Construction.Native.ExecutableCompiler.compile_primrec
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:07:39.251943+00:00
-- url     : https://prove2.me/submissions/e6a06592-a3d7-441c-b3a5-2d666c2f49c2

import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
import Definitions.hex_7d.hex_3f.Def_Tile_Simulation_CanonicalSeedSerialization

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Simulation.BoundedLengthSearch
section

namespace Tile

namespace Simulation

namespace BoundedLengthSearch

theorem firstBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {m : α → ℕ} (hP : Primrec₂ P) (hm : Primrec m) :
    Primrec (fun a => firstBelow (P a) (m a)) := by
  unfold firstBelow
  refine Primrec.nat_rec' (h := fun a p => Option.casesOn (motive := fun _ => Option ℕ) p.2
    (bif P a p.1 then some p.1 else none) some) hm (Primrec.const none) ?_
  exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.cond (hP.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const none))
    (Primrec.option_some.comp Primrec.snd).to₂).to₂

theorem anyBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {m : α → ℕ} (hP : Primrec₂ P) (hm : Primrec m) :
    Primrec (fun a => anyBelow (P a) (m a)) :=
  Primrec.option_isSome.comp (firstBelow_primrec hP hm)

theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem seqAt_primrec : Primrec (fun q : ℕ × ℕ × ℕ => seqAt q.1 q.2.1 q.2.2) := by
  unfold seqAt
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (nat_pow_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    Primrec.fst

theorem leastLength_primrec {α : Type*} [Primcodable α] {A Lmax : α → ℕ}
    {valid : α → ℕ → ℕ → Bool} (hA : Primrec A) (hL : Primrec Lmax)
    (hvalid : Primrec (fun x : α × ℕ × ℕ => valid x.1 x.2.1 x.2.2)) :
    Primrec (fun a => leastLength (A a) (Lmax a) (valid a)) := by
  have hpow : Primrec₂ (fun (a : α) (len : ℕ) => A a ^ len) :=
    (nat_pow_primrec.comp (hA.comp Primrec.fst) Primrec.snd).to₂
  have hinner : Primrec₂ (fun (y : α × ℕ) (idx : ℕ) => valid y.1 y.2 idx) :=
    (hvalid.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hany : Primrec₂ (fun (a : α) (len : ℕ) => anyBelow (valid a len) (A a ^ len)) :=
    (anyBelow_primrec hinner (hpow.comp Primrec.fst Primrec.snd)).to₂
  have hfirst : Primrec (fun a => firstBelow (fun len => anyBelow (valid a len) (A a ^ len))
      (Lmax a + 1)) :=
    firstBelow_primrec hany (Primrec.succ.comp hL)
  have hbranch : Primrec₂ (fun (a : α) (len : ℕ) =>
      (firstBelow (valid a len) (A a ^ len)).map fun idx => (len, idx)) := by
    have hfb : Primrec (fun y : α × ℕ => firstBelow (valid y.1 y.2) (A y.1 ^ y.2)) :=
      firstBelow_primrec hinner (hpow.comp Primrec.fst Primrec.snd)
    exact (Primrec.option_map hfb
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  unfold leastLength
  exact Primrec.option_casesOn hfirst (Primrec.const none) hbranch

end BoundedLengthSearch

end Simulation

end Tile



end

-- source: Tile.Simulation.IntPrimrec
section

namespace Tile

namespace Simulation

namespace IntPrimrec

theorem intEquivNat_ofNat (n : ℕ) : Equiv.intEquivNat (Int.ofNat n) = 2 * n := by
  show Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp

theorem intEquivNat_negSucc (n : ℕ) : Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 := by
  show Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  simp

/-- The code of an integer, as used by the `Primcodable ℤ` instance. -/
theorem encode_eq (z : ℤ) :
    @Encodable.encode ℤ (Primcodable.toEncodable) z = Equiv.intEquivNat z := rfl

/-- `Int.toNat` read off the code. -/
theorem toNat_primrec : Primrec Int.toNat := by
  have hG : Primrec (fun m : ℕ => bif m % 2 == 0 then m / 2 else 0) :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)
  refine (hG.comp Primrec.encode).of_eq fun z => ?_
  rw [encode_eq]
  cases z with
  | ofNat n =>
      rw [intEquivNat_ofNat]
      have h1 : 2 * n % 2 = 0 := by omega
      have h2 : 2 * n / 2 = n := by omega
      simp [h1, h2]
  | negSucc n =>
      rw [intEquivNat_negSucc]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      simp [h1]

/-- `fun z => (-z).toNat` read off the code. -/
theorem negToNat_primrec : Primrec (fun z : ℤ => (-z).toNat) := by
  have hG : Primrec (fun m : ℕ => bif m % 2 == 0 then 0 else m / 2 + 1) :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  refine (hG.comp Primrec.encode).of_eq fun z => ?_
  rw [encode_eq]
  cases z with
  | ofNat n =>
      rw [intEquivNat_ofNat]
      have h1 : 2 * n % 2 = 0 := by omega
      simp only [h1, beq_self_eq_true, cond_true]
      rw [Int.ofNat_eq_natCast]
      exact (Int.toNat_eq_zero.mpr (by omega)).symm
  | negSucc n =>
      rw [intEquivNat_negSucc]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      rw [Int.neg_negSucc]
      simp [h1, h2]

/-- The difference of two naturals, written as a code. -/
theorem ofPair_primrec : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  have hF : Primrec₂ (fun a b : ℕ => if b ≤ a then 2 * (a - b) else 2 * (b - a - 1) + 1) := by
    have h1 : Primrec (fun p : ℕ × ℕ => 2 * (p.1 - p.2)) :=
      Primrec.nat_mul.comp (Primrec.const 2) Primrec.nat_sub
    have h2 : Primrec (fun p : ℕ × ℕ => 2 * (p.2 - p.1 - 1) + 1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
    exact Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) h1 h2
  refine ((Primrec.ofNat ℤ).comp hF).of_eq fun p => ?_
  obtain ⟨a, b⟩ := p
  apply Encodable.encode_injective
  rw [Denumerable.encode_ofNat, encode_eq]
  dsimp only
  by_cases hab : b ≤ a
  · have hz : (a : ℤ) - b = Int.ofNat (a - b) := by
      rw [Int.ofNat_eq_natCast]; push_cast [hab]; ring
    rw [hz, intEquivNat_ofNat]
    simp [hab]
  · have hz : (a : ℤ) - b = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]; push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]; ring
    rw [hz, intEquivNat_negSucc]
    simp [hab]

theorem natCast_primrec : Primrec (fun n : ℕ => (n : ℤ)) :=
  (ofPair_primrec.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp

theorem int_split (z : ℤ) : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) :=
  (Int.toNat_sub_toNat_neg z).symm

theorem neg_primrec : Primrec (fun z : ℤ => -z) :=
  (ofPair_primrec.comp negToNat_primrec toNat_primrec).of_eq fun z => by
    conv_rhs => rw [int_split z]
    ring

theorem add_primrec : Primrec₂ (fun z w : ℤ => z + w) := by
  refine (ofPair_primrec.comp
    (Primrec.nat_add.comp (toNat_primrec.comp Primrec.fst) (toNat_primrec.comp Primrec.snd))
    (Primrec.nat_add.comp (negToNat_primrec.comp Primrec.fst)
      (negToNat_primrec.comp Primrec.snd))).of_eq fun p => ?_
  obtain ⟨z, w⟩ := p
  dsimp only
  push_cast
  conv_rhs => rw [int_split z, int_split w]
  ring

theorem sub_primrec : Primrec₂ (fun z w : ℤ => z - w) :=
  (add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

theorem mul_primrec : Primrec₂ (fun z w : ℤ => z * w) := by
  have ha := toNat_primrec.comp (Primrec.fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  have hb := negToNat_primrec.comp (Primrec.fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  have hc := toNat_primrec.comp (Primrec.snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  have hd := negToNat_primrec.comp (Primrec.snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  refine (ofPair_primrec.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc))).of_eq
    fun p => ?_
  obtain ⟨z, w⟩ := p
  dsimp only
  push_cast
  conv_rhs => rw [int_split z, int_split w]
  ring

end IntPrimrec

end Simulation

end Tile



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

theorem decodeTileId_of_le (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : index.tileCount ≤ tileId) :
    index.decodeTileId tileId = fun _ => none :=
  dif_neg (Nat.not_lt.mpr h)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalSeedSerialization
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace CanonicalTargetCode

open ATAM

variable {d : ℕ}

theorem withSeedPair_primrec : Primrec (withSeedPair (d := d)) := by
  have hto : Primrec (CanonicalTargetCode.equivData d) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hfrom : Primrec (CanonicalTargetCode.equivData d).symm := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hdata : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      CanonicalTargetCode.equivData d input.1) :=
    hto.comp Primrec.fst
  have hglues : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      (CanonicalTargetCode.equivData d input.1).1) :=
    Primrec.fst.comp hdata
  have htiles : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      (CanonicalTargetCode.equivData d input.1).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hdata)
  have htemperature : Primrec
      (fun input : CanonicalTargetCode d × List SeedEntry =>
        (CanonicalTargetCode.equivData d input.1).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have htuple : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      ((CanonicalTargetCode.equivData d input.1).1,
        (CanonicalTargetCode.equivData d input.1).2.1,
        input.2,
        (CanonicalTargetCode.equivData d input.1).2.2.2)) := by
    exact hglues.pair (htiles.pair (Primrec.snd.pair htemperature))
  exact (hfrom.comp htuple).of_eq fun input => rfl

end CanonicalTargetCode

end Simulation

end Tile



end

-- source: Tile.Simulation.SeedListReplay
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace SeedListReplay

open ATAM Geometry

universe v

noncomputable section

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

section Run

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

end Run

section Complete

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

end Complete

theorem coords_primrec : Primrec SeedPlacementCode.coords :=
  (Primrec.fst.comp (Primrec.of_equiv (e := SeedPlacementCode.equivData))).of_eq
    fun _ => rfl

theorem tileId_primrec : Primrec SeedPlacementCode.tileId :=
  (Primrec.snd.comp (Primrec.of_equiv (e := SeedPlacementCode.equivData))).of_eq
    fun _ => rfl

theorem mk_primrec : Primrec₂ (fun (l : List ℤ) (t : ℕ) => (⟨l, t⟩ : SeedPlacementCode)) :=
  ((Primrec.of_equiv_symm (e := SeedPlacementCode.equivData)).comp
    (Primrec.pair Primrec.fst Primrec.snd)).to₂

theorem all_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.all p = l.foldr (fun a acc => p a && acc) true
  | [] => rfl
  | a :: l => by rw [List.all_cons, List.foldr_cons, all_eq_foldr p l]

theorem any_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.any p = l.foldr (fun a acc => p a || acc) false
  | [] => rfl
  | a :: l => by rw [List.any_cons, List.foldr_cons, any_eq_foldr p l]

theorem find?_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.find? p = l.foldr (fun a acc => bif p a then some a else acc) none
  | [] => rfl
  | a :: l => by
      rw [List.find?_cons, List.foldr_cons, ← find?_eq_foldr p l]
      cases p a <;> rfl

theorem samePos_primrec (d : ℕ) :
    Primrec (fun x : SeedPlacementCode × SeedPlacementCode => samePos d x.1 x.2) := by
  have hstep : Primrec₂ (fun (x : SeedPlacementCode × SeedPlacementCode) (q : ℕ × Bool) =>
      (x.1.coords.getD q.1 0 == x.2.coords.getD q.1 0) && q.2) :=
    (Primrec.and.comp
      (Primrec.beq.comp
        ((Primrec.list_getD 0).comp (coords_primrec.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        ((Primrec.list_getD 0).comp (coords_primrec.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_foldr (f := fun _ : SeedPlacementCode × SeedPlacementCode =>
    List.range d) (g := fun _ => true) (Primrec.const _) (Primrec.const _) hstep
  refine h.of_eq fun x => ?_
  unfold samePos
  rw [all_eq_foldr]

theorem lookupAt_primrec (d : ℕ) :
    Primrec (fun x : List SeedPlacementCode × SeedPlacementCode => lookupAt d x.1 x.2) := by
  have hstep : Primrec₂ (fun (x : List SeedPlacementCode × SeedPlacementCode)
      (q : SeedPlacementCode × Option SeedPlacementCode) =>
      bif samePos d q.1 x.2 then some q.1 else q.2) :=
    (Primrec.cond ((samePos_primrec d).comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_foldr (f := fun x : List SeedPlacementCode × SeedPlacementCode => x.1)
    (g := fun _ => none) Primrec.fst (Primrec.const _) hstep
  refine h.of_eq fun x => ?_
  unfold lookupAt
  rw [find?_eq_foldr]

theorem nbCode_primrec (d : ℕ) :
    Primrec (fun x : SeedPlacementCode × Direction d => nbCode d x.1 x.2) := by
  have hl : Primrec (fun x : SeedPlacementCode × Direction d =>
      List.ofFn fun i : Fin d => x.2.step i + x.1.coords.getD i 0) := by
    refine Primrec.list_ofFn fun i => ?_
    exact IntPrimrec.add_primrec.comp ((Primrec.dom_finite fun e : Direction d => e.step i).comp
      Primrec.snd) ((Primrec.list_getD 0).comp (coords_primrec.comp Primrec.fst)
        (Primrec.const _))
  exact (mk_primrec.comp hl (Primrec.const 0)).of_eq fun _ => rfl

theorem capId_primrec (index : PlatformTileIndex platform) : Primrec (capId index) :=
  Primrec.fin_val_iff.1 ((Primrec.nat_min.comp Primrec.id (Primrec.const _)).of_eq
    fun _ => rfl)

theorem decodeTileId_capId (index : PlatformTileIndex platform) (t : ℕ) :
    index.decodeTileId (capId index t) = index.decodeTileId t := by
  unfold capId
  dsimp only
  by_cases h : t < index.tileCount
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h), index.decodeTileId_of_le le_rfl,
      index.decodeTileId_of_le (not_lt.mp h)]

theorem bondB_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : ℕ × ℕ × Direction d => bondB index x.1 x.2.1 x.2.2) := by
  have hcap := capId_primrec index
  have h := (Primrec.dom_finite fun y : Fin (index.tileCount + 1) ×
      Fin (index.tileCount + 1) × Direction d => bondB index y.1 y.2.1 y.2.2).comp
    (Primrec.pair (hcap.comp Primrec.fst)
      (Primrec.pair (hcap.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
  refine h.of_eq fun x => ?_
  unfold bondB
  simp only [decodeTileId_capId]

theorem nbOK_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : (List SeedPlacementCode × SeedPlacementCode) × Direction d =>
      nbOK index x.1.1 x.1.2 x.2) := by
  have hlook : Primrec (fun x : (List SeedPlacementCode × SeedPlacementCode) × Direction d =>
      lookupAt d x.1.1 (nbCode d x.1.2 x.2)) :=
    (lookupAt_primrec d).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      ((nbCode_primrec d).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hbond : Primrec₂ (fun (x : (List SeedPlacementCode × SeedPlacementCode) × Direction d)
      (u : SeedPlacementCode) => bondB index x.1.2.tileId u.tileId x.2) :=
    ((bondB_primrec index).comp (Primrec.pair
      (tileId_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (tileId_primrec.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Primrec.option_casesOn hlook (Primrec.const false) hbond).of_eq fun _ => rfl

theorem attachB_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × SeedPlacementCode => attachB index x.1 x.2) := by
  have hvac : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      (lookupAt d x.1 x.2).isNone) :=
    (Primrec.option_casesOn (lookupAt_primrec d) (Primrec.const true)
      (Primrec.const false).to₂).of_eq fun x => by cases lookupAt d x.1 x.2 <;> rfl
  have hlt : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      decide (x.2.tileId < index.tileCount)) :=
    Primrec.nat_lt.decide.comp (tileId_primrec.comp Primrec.snd) (Primrec.const _)
  have hlen : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      decide (x.2.coords.length = d)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp (coords_primrec.comp Primrec.snd))
      (Primrec.const _)
  have hstep : Primrec₂ (fun (x : List SeedPlacementCode × SeedPlacementCode)
      (q : Direction d × Bool) => nbOK index x.1 x.2 q.1 || q.2) :=
    (Primrec.or.comp ((nbOK_primrec index).comp (Primrec.pair Primrec.fst
      (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂
  have hany := Primrec.list_foldr (f := fun _ : List SeedPlacementCode × SeedPlacementCode =>
    dirs d) (g := fun _ => false) (Primrec.const _) (Primrec.const _) hstep
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hvac hlt) hlen) hany).of_eq
    fun x => ?_
  unfold attachB
  rw [any_eq_foldr]

theorem foldl_validStep (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode) (b : Bool),
      h.foldl (validStep index) (b, L) = (b && valid index L h, L ++ h)
  | [], L, b => by simp [valid]
  | c :: h, L, b => by
      rw [List.foldl_cons, show validStep index (b, L) c = (b && attachB index L c, L ++ [c])
        from rfl, foldl_validStep index h (L ++ [c])]
      simp only [valid, Bool.and_assoc, List.append_assoc, List.singleton_append]

theorem valid_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × List SeedPlacementCode =>
      valid index x.1 x.2) := by
  have hstep : Primrec₂ (fun (_ : List SeedPlacementCode × List SeedPlacementCode)
      (q : (Bool × List SeedPlacementCode) × SeedPlacementCode) => validStep index q.1 q.2) :=
    ((Primrec.pair
      (Primrec.and.comp (Primrec.fst.comp Primrec.fst)
        ((attachB_primrec index).comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          Primrec.snd)))
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).comp
      Primrec.snd).to₂
  have h := Primrec.list_foldl (f := fun x : List SeedPlacementCode × List SeedPlacementCode =>
    x.2) (g := fun x => (true, x.1)) Primrec.snd
    (Primrec.pair (Primrec.const true) Primrec.fst) hstep
  refine (Primrec.fst.comp h).of_eq fun x => ?_
  rw [foldl_validStep]
  rfl

end

end SeedListReplay

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalSingletonRoot
section

set_option autoImplicit false

namespace Tile.Simulation.CanonicalSingletonRoot

open Tile.ATAM

attribute [local irreducible] CanonicalTargetCode.tileFinset
  CanonicalTargetCode.decodeSeed

/-- The literal singleton-root code transformation is primitive recursive. -/
theorem rootCode_primrec : Primrec rootCode := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have hhead : Primrec (fun code : CanonicalTargetCode 2 =>
      code.seed.headD ((⟨[0, 0]⟩ : PositionCode), 0)) := by
    refine (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
      (Primrec.const ((⟨[0, 0]⟩ : PositionCode), 0))).of_eq ?_
    intro code
    cases code.seed <;> rfl
  have hsingle : Primrec (fun code : CanonicalTargetCode 2 =>
      [code.seed.headD ((⟨[0, 0]⟩ : PositionCode), 0)]) :=
    Primrec.list_cons.comp hhead (Primrec.const [])
  exact (CanonicalTargetCode.withSeedPair_primrec (d := 2)).comp
    (Primrec.id.pair hsingle)

end Tile.Simulation.CanonicalSingletonRoot



end

-- source: Tile.Simulation.SeedListSearch
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace SeedListSearch

open SeedListReplay BoundedLengthSearch

universe v

noncomputable section

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

theorem histAt_primrec (N : ℕ) :
    Primrec (fun x : List (List ℤ) × ℕ × ℕ => histAt x.1 N x.2.1 x.2.2) := by
  have hA : Primrec (fun x : List (List ℤ) × ℕ × ℕ => x.1.length * N) :=
    Primrec.nat_mul.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const N)
  have hs : Primrec (fun x : List (List ℤ) × ℕ × ℕ => seqAt (x.1.length * N) x.2.1 x.2.2) :=
    seqAt_primrec.comp (Primrec.pair hA Primrec.snd)
  exact (mk_primrec.comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.nat_div.comp hs (Primrec.const N)))
    (Primrec.nat_mod.comp hs (Primrec.const N))).of_eq fun _ => rfl

theorem hist_primrec (N : ℕ) :
    Primrec (fun x : List (List ℤ) × ℕ × ℕ => hist x.1 N x.2.1 x.2.2) := by
  have hj : Primrec₂ (fun (x : List (List ℤ) × ℕ × ℕ) (j : ℕ) => histAt x.1 N x.2.1 j) :=
    ((histAt_primrec N).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) hj).of_eq
    fun _ => rfl

theorem grow_primrec (index : PlatformTileIndex platform) {α : Type*} [Primcodable α]
    {L : α → List SeedPlacementCode} {E : α → List (List ℤ)}
    {accept : α → List SeedPlacementCode → Bool} {Lmax : α → ℕ}
    (hL : Primrec L) (hE : Primrec E) (haccept : Primrec₂ accept) (hLmax : Primrec Lmax) :
    Primrec (fun a => grow index (L a) (E a) (accept a) (Lmax a)) := by
  have hhist : Primrec (fun x : α × ℕ × ℕ => hist (E x.1) index.tileCount x.2.2 x.2.1) :=
    (hist_primrec index.tileCount).comp (Primrec.pair (hE.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
  have hsv : Primrec (fun x : α × ℕ × ℕ =>
      searchValid index (L x.1) (E x.1) (accept x.1) x.2.1 x.2.2) := by
    have happ : Primrec (fun x : α × ℕ × ℕ => L x.1 ++ hist (E x.1) index.tileCount x.2.2 x.2.1) :=
      Primrec.list_append.comp (hL.comp Primrec.fst) hhist
    exact (Primrec.and.comp ((valid_primrec index).comp (Primrec.pair (hL.comp Primrec.fst) hhist))
      (haccept.comp Primrec.fst happ)).of_eq fun _ => rfl
  have hA : Primrec (fun a => (E a).length * index.tileCount) :=
    Primrec.nat_mul.comp (Primrec.list_length.comp hE) (Primrec.const _)
  have hsearch := leastLength_primrec (valid := fun a => searchValid index (L a) (E a) (accept a))
    hA hLmax hsv
  have hsome : Primrec₂ (fun (a : α) (r : ℕ × ℕ) => L a ++ hist (E a) index.tileCount r.2 r.1) :=
    (Primrec.list_append.comp (hL.comp Primrec.fst) ((hist_primrec index.tileCount).comp
      (Primrec.pair (hE.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))))).to₂
  exact (Primrec.option_casesOn hsearch hL hsome).of_eq fun _ => rfl

end

end SeedListSearch

end Simulation

end Tile



end

-- source: Tile.Simulation.PlatformSymbolTable
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Reading a datum is primitive recursive, for every datum of the fixed
finite platform. -/
theorem readSymbol_primrec {β : Type*} [Primcodable β]
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β) :
    Primrec (index.readSymbol default f) :=
  Primrec.nat_casesOn₁ default
    ((Primrec.list_getD default).comp (Primrec.const _) Primrec.id)

/-- Natural exponentiation is primitive recursive. -/
theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem symbolAt_primrec (index : PlatformTileIndex platform) :
    Primrec₂ index.symbolAt := by
  unfold symbolAt
  exact (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst
      (nat_pow_primrec.comp (Primrec.const _) Primrec.snd))
    (Primrec.const _)).to₂

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Construction.Seed.CarriedWordSelectionPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Geometry Tile.Simulation Tile.ATAM

open Tile.Construction.Encoding.SideEncoder (Mark tileAt markAt Binds LaterBinds)

open Tile.Construction.Select.CarriedWordSelection (codeTab segDir side4)

open Tile.Simulation.BoundedLengthSearch (anyBelow anyBelow_primrec)

variable (code : CanonicalTargetCode 2)

variable (hcode : code.Valid)

theorem glueStrengths_primrec :
    Primrec (fun code : CanonicalTargetCode 2 => code.glueStrengths) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp hdata

theorem tiles_primrec : Primrec (fun code : CanonicalTargetCode 2 => code.tiles) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp (Primrec.snd.comp hdata)

theorem faces_primrec : Primrec TileCode.faces := by
  have h : Primrec TileCode.equivList := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact h

theorem rawPort_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × TileCode × ℕ => rawPort x.1 x.2.1 x.2.2) := by
  unfold rawPort
  have hget : Primrec (fun x : CanonicalTargetCode 2 × TileCode × ℕ =>
      x.2.1.faces.getD x.2.2 none) :=
    (Primrec.list_getD none).comp (faces_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hin : Primrec₂ (fun (x : CanonicalTargetCode 2 × TileCode × ℕ) (g : ℕ) =>
      if g < x.1.glueStrengths.length then some g else none) :=
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd
        (Primrec.list_length.comp (glueStrengths_primrec.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact Primrec.option_bind hget hin

theorem rawBond_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × Option ℕ × Option ℕ =>
      rawBond x.1 x.2.1 x.2.2) := by
  unfold rawBond
  have hy : Primrec₂ (fun (p : (CanonicalTargetCode 2 × Option ℕ × Option ℕ) × ℕ) (y : ℕ) =>
      if p.2 = y then p.1.1.glueStrengths.getD p.2 0 else 0) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp
        (glueStrengths_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)).to₂
  have hinner : Primrec₂ (fun (x : CanonicalTargetCode 2 × Option ℕ × Option ℕ) (a : ℕ) =>
      Option.casesOn (motive := fun _ => ℕ) x.2.2 0 fun y =>
        if a = y then x.1.glueStrengths.getD a 0 else 0) :=
    (Primrec.option_casesOn (o := fun p : (CanonicalTargetCode 2 × Option ℕ × Option ℕ) × ℕ =>
      p.1.2.2) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0) hy).to₂
  exact Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const 0) hinner

theorem bindsRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      bindsRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold bindsRaw
  have hcode : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ => x.1) := Primrec.fst
  have hs : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpi : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      rawPort x.1 (x.1.tiles.getD x.2.2.2 TileCode.blank) (dirIn x.2.2.1)) :=
    rawPort_primrec.comp (Primrec.pair hcode (Primrec.pair
      ((Primrec.list_getD TileCode.blank).comp (tiles_primrec.comp hcode)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      ((Primrec.dom_finite dirIn).comp hs)))
  have hpj : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      rawPort x.1 (x.1.tiles.getD x.2.1 TileCode.blank) (dirOut x.2.2.1)) :=
    rawPort_primrec.comp (Primrec.pair hcode (Primrec.pair
      ((Primrec.list_getD TileCode.blank).comp (tiles_primrec.comp hcode)
        (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_finite dirOut).comp hs)))
  have hb := rawBond_primrec.comp (Primrec.pair hcode (Primrec.pair hpi hpj))
  exact Primrec.not.comp (Primrec.beq.comp hb (Primrec.const 0))

theorem laterRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      laterRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold laterRaw
  have hP : Primrec₂ (fun (x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ) (k : ℕ) =>
      decide (x.2.2.2 < k) && bindsRaw x.1 x.2.1 x.2.2.1 k) := by
    refine (Primrec.and.comp
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.fst))) Primrec.snd)
      (bindsRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd))))).to₂
  exact anyBelow_primrec hP (Primrec.list_length.comp (tiles_primrec.comp Primrec.fst))

theorem markRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      markRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold markRaw
  exact Primrec.cond bindsRaw_primrec
    (Primrec.cond laterRaw_primrec (Primrec.const Mark.y) (Primrec.const Mark.f))
    (Primrec.const Mark.n)

/-- **The raw flag table is primitive recursive** in `(code, r, s)`. -/
theorem codeTabRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => codeTabRaw x.1 x.2.1 x.2.2) := by
  unfold codeTabRaw
  have hlen : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => x.1.tiles.length) :=
    Primrec.list_length.comp (tiles_primrec.comp Primrec.fst)
  have hr : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : PrimrecPred (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 =>
      1 ≤ x.2.1 ∧ x.2.1 - 1 < x.1.tiles.length) :=
    (Primrec.nat_le.comp (Primrec.const 1) hr).and
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp hr (Primrec.const 1)) hlen)
  have hmap : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 =>
      (List.range x.1.tiles.length).map (markRaw x.1 (x.2.1 - 1) x.2.2)) :=
    Primrec.list_map (Primrec.list_range.comp hlen)
      (markRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_sub.comp (hr.comp Primrec.fst) (Primrec.const 1))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂
  exact Primrec.ite hc hmap (Primrec.const [])

end Tile.Construction.Seed.CarriedWordSelectionPrimrec



end

-- source: Tile.Construction.Seed.CarriedWordPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordPrimrec

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Seed.CarriedWordSelectionPrimrec

instance : Finite Mark := Finite.of_equiv (Fin 3) markEquiv.symm

instance : Finite Sym := Finite.of_equiv SymData symEquiv.symm

theorem marksEquiv_primrec : Primrec marksEquiv := Primrec.of_equiv

theorem marksEquiv_symm_primrec : Primrec marksEquiv.symm := Primrec.of_equiv_symm

theorem sstar_primrec : Primrec Marks.sstar :=
  (Primrec.fst.comp marksEquiv_primrec).of_eq fun _ => rfl

theorem bstar_primrec : Primrec Marks.bstar :=
  (Primrec.fst.comp (Primrec.snd.comp marksEquiv_primrec)).of_eq fun _ => rfl

theorem bdag_primrec : Primrec Marks.bdag :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp marksEquiv_primrec))).of_eq
    fun _ => rfl

theorem live_primrec : Primrec Marks.live :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    marksEquiv_primrec)))).of_eq fun _ => rfl

theorem em_primrec : Primrec Marks.em :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp marksEquiv_primrec))))).of_eq fun _ => rfl

theorem t_primrec : Primrec Marks.t :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp marksEquiv_primrec))))).of_eq fun _ => rfl

theorem symD_primrec : Primrec Sym.D := Primrec.dom_finite _

theorem symS_primrec : Primrec Sym.S := Primrec.dom_finite _

theorem symSEG_primrec : Primrec Sym.SEG := Primrec.dom_finite _

theorem symP_primrec : Primrec Sym.P := Primrec.dom_finite _

theorem symCnt_primrec : Primrec (fun p : Bool × Bool => Sym.cnt p.1 p.2) :=
  Primrec.dom_finite _

theorem symB_primrec : Primrec (fun p : Bool × Bool => Sym.B p.1 p.2) :=
  Primrec.dom_finite _

theorem symFlag_primrec : Primrec (fun p : Mark × Bool × Bool => Sym.flag p.1 p.2.1 p.2.2) :=
  Primrec.dom_finite _

theorem cbSyms_eq (ss : Option ℕ) :
    ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
      cbSyms ss i cs = (List.range cs.length).flatMap fun k =>
        Sym.S (decide (ss = some (i + k))) ::
          (cs.getD k []).map fun x => Sym.cnt x.1 x.2 := by
  intro i cs
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h : ∀ k, i + 1 + k = i + (k + 1) := by intro k; omega
      simp only [cbSyms, ih (i + 1), h, Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ, List.cons_append]

theorem flagSyms_eq (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      flagSyms L em t i ms = (List.range ms.length).map fun k =>
        Sym.flag (ms.getD k Mark.n) (L && decide (em = some (i + k)))
          (L && decide (t = some (i + k))) := by
  intro i ms
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h : ∀ k, i + 1 + k = i + (k + 1) := by intro k; omega
      simp only [flagSyms, ih (i + 1), h, Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ, Function.comp_def]

theorem recsFrom_eq (c : Content) (mk : Marks) :
    ∀ (r k : ℕ), recsFrom c mk r k = (List.range k).flatMap fun j => recSyms c mk (r + j) := by
  intro r k
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h : ∀ j, r + 1 + j = r + (j + 1) := by intro j; omega
      simp only [recsFrom, ih (r + 1), h, Nat.add_zero]

section Layout

variable {α : Type*} [Primcodable α] {c : α → Content} {mk : α → Marks}

theorem cbSyms_primrec {ss : α → Option ℕ} {i : α → ℕ} {cs : α → List (List (Bool × Bool))}
    (hss : Primrec ss) (hi : Primrec i) (hcs : Primrec cs) :
    Primrec (fun a => cbSyms (ss a) (i a) (cs a)) := by
  refine (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hcs))
    (Primrec.list_cons.comp
      (symS_primrec.comp (Primrec.eq.decide.comp (hss.comp Primrec.fst)
        (Primrec.option_some.comp (Primrec.nat_add.comp (hi.comp Primrec.fst) Primrec.snd))))
      (Primrec.list_map ((Primrec.list_getD []).comp (hcs.comp Primrec.fst) Primrec.snd)
        (symCnt_primrec.comp Primrec.snd).to₂)).to₂).of_eq fun a => ?_
  rw [cbSyms_eq]

theorem flagSyms_primrec {L : α → Bool} {em t : α → Option ℕ} {i : α → ℕ}
    {ms : α → List Mark} (hL : Primrec L) (hem : Primrec em) (ht : Primrec t)
    (hi : Primrec i) (hms : Primrec ms) :
    Primrec (fun a => flagSyms (L a) (em a) (t a) (i a) (ms a)) := by
  have hik : Primrec (fun p : α × ℕ => some (i p.1 + p.2)) :=
    Primrec.option_some.comp (Primrec.nat_add.comp (hi.comp Primrec.fst) Primrec.snd)
  refine (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hms))
    (symFlag_primrec.comp (Primrec.pair
      ((Primrec.list_getD Mark.n).comp (hms.comp Primrec.fst) Primrec.snd)
      (Primrec.pair
        (Primrec.and.comp (hL.comp Primrec.fst)
          (Primrec.eq.decide.comp (hem.comp Primrec.fst) hik))
        (Primrec.and.comp (hL.comp Primrec.fst)
          (Primrec.eq.decide.comp (ht.comp Primrec.fst) hik))))).to₂).of_eq fun a => ?_
  rw [flagSyms_eq]

variable (hn : Primrec fun a => (c a).n) (hdig : Primrec fun a => (c a).dig)
  (hcb : Primrec fun a => (c a).cb)
  (htab : Primrec fun x : α × ℕ × Fin 4 => (c x.1).tab x.2.1 x.2.2)
  (hprobe : Primrec fun a => (c a).probe) (hmk : Primrec mk)

include htab hmk in
theorem segSyms_primrec :
    Primrec (fun x : α × ℕ × Fin 4 =>
      segSyms (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2.1 x.2.2) := by
  have hlive : Primrec (fun x : α × ℕ × Fin 4 =>
      decide ((mk x.1).live = some (x.2.1, x.2.2))) :=
    Primrec.eq.decide.comp (live_primrec.comp (hmk.comp Primrec.fst))
      (Primrec.option_some.comp Primrec.snd)
  unfold segSyms
  exact Primrec.list_cons.comp (symSEG_primrec.comp hlive)
    (flagSyms_primrec hlive (em_primrec.comp (hmk.comp Primrec.fst))
      (t_primrec.comp (hmk.comp Primrec.fst)) (Primrec.const 0) htab)

include htab hmk in
theorem recSyms_primrec :
    Primrec (fun x : α × ℕ => recSyms (c x.1) (mk x.1) x.2) := by
  have hseg := segSyms_primrec (c := c) (mk := mk) htab hmk
  have hs : ∀ s : Fin 4, Primrec (fun x : α × ℕ =>
      segSyms (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2 s) := fun s =>
    hseg.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const s)))
  have hsegs : Primrec (fun x : α × ℕ =>
      segsOf (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2) := by
    unfold segsOf
    exact Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (hs 0) (hs 1)) (hs 2)) (hs 3)
  unfold recSyms
  exact Primrec.list_cons.comp
    (symB_primrec.comp (Primrec.pair
      (Primrec.eq.decide.comp (bstar_primrec.comp (hmk.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd))
      (Primrec.eq.decide.comp (bdag_primrec.comp (hmk.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd))))
    hsegs

include hn hdig hcb htab hprobe hmk in
/-- **The rendered carried word is primitive recursive.** -/
theorem render_primrec : Primrec (fun a => render (c a) (mk a)) := by
  have hrec := recSyms_primrec (c := c) (mk := mk) htab hmk
  have hrecs : Primrec (fun a => recsFrom (c a) (mk a) 1 (c a).n) := by
    refine (Primrec.list_flatMap (Primrec.list_range.comp hn)
      (hrec.comp (Primrec.pair Primrec.fst
        (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))).to₂).of_eq fun a => ?_
    rw [recsFrom_eq]
  have hpre : Primrec (fun a => preSyms (c a) (mk a)) := by
    unfold preSyms
    exact Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_cons.comp (symD_primrec.comp (Primrec.fst.comp hdig))
        (Primrec.list_cons.comp (symD_primrec.comp (Primrec.snd.comp hdig))
          (Primrec.const [])))
      (cbSyms_primrec (sstar_primrec.comp hmk) (Primrec.const 0) hcb))
      (Primrec.const [Sym.S false])
  have hpost : Primrec (fun a => postSyms (c a)) := by
    unfold postSyms
    exact Primrec.list_cons.comp (Primrec.const (Sym.S false))
      (Primrec.list_append.comp (Primrec.list_map hprobe (symP_primrec.comp Primrec.snd).to₂)
        (Primrec.const [Sym.S false, Sym.E]))
  have hB0 : Primrec (fun a => Sym.B (decide ((mk a).bstar = some 0))
      (decide ((mk a).bdag = some 0))) :=
    symB_primrec.comp (Primrec.pair
      (Primrec.eq.decide.comp (bstar_primrec.comp hmk) (Primrec.const (some 0)))
      (Primrec.eq.decide.comp (bdag_primrec.comp hmk) (Primrec.const (some 0))))
  unfold render
  exact Primrec.list_append.comp (Primrec.list_append.comp hpre
    (Primrec.list_cons.comp hB0 hrecs)) hpost

end Layout

/-- Any per-symbol bit encoding of a primitive recursive word is primitive
recursive. -/
theorem flatMap_sym_primrec {α : Type*} [Primcodable α] {w : α → List Sym}
    (enc : Sym → List Bool) (hw : Primrec w) :
    Primrec (fun a => (w a).flatMap enc) :=
  Primrec.list_flatMap hw ((Primrec.dom_finite enc).comp Primrec.snd).to₂

end Tile.Construction.Seed.CarriedWordPrimrec



end

-- source: Tile.Simulation.BlockEnvelopePrimrec
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace BlockEnvelope

open ATAM Geometry SeedListReplay IntPrimrec BoundedLengthSearch

universe v

noncomputable section

theorem positionCode_coords_primrec : Primrec PositionCode.coords := by
  have h : Primrec PositionCode.equivList := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact h

theorem codeSeed_primrec : Primrec (fun code : CanonicalTargetCode 2 => code.seed) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))

theorem code2_primrec : Primrec code2 :=
  (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0))
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 1))
      (Primrec.const []))).of_eq fun _ => rfl

theorem embedC_primrec : Primrec embedC :=
  (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0))
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 1))
      (Primrec.const [0]))).of_eq fun _ => rfl

theorem shiftC_primrec : Primrec (fun x : List ℤ × Direction 3 => shiftC x.1 x.2) := by
  have h : Primrec (fun x : List ℤ × Direction 3 =>
      List.ofFn fun i : Fin 3 => x.2.step i + x.1.getD i 0) := by
    refine Primrec.list_ofFn fun i => ?_
    exact add_primrec.comp ((Primrec.dom_finite fun e : Direction 3 => e.step i).comp
      Primrec.snd) ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const _))
  exact h.of_eq fun _ => rfl

theorem blocksC_primrec : Primrec blocksC := by
  have he : Primrec (fun e : PositionCode × ℕ => embedC e.1.coords) :=
    embedC_primrec.comp (positionCode_coords_primrec.comp Primrec.fst)
  have hsh : Primrec₂ (fun (y : List (PositionCode × ℕ) × (PositionCode × ℕ))
      (dir : Direction 3) => shiftC (embedC y.2.1.coords) dir) :=
    (shiftC_primrec.comp (Primrec.pair (he.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd)).to₂
  have hblk : Primrec₂ (fun (_ : List (PositionCode × ℕ)) (e : PositionCode × ℕ) =>
      embedC e.1.coords :: (dirs 3).map (shiftC (embedC e.1.coords))) :=
    (Primrec.list_cons.comp (he.comp Primrec.snd)
      ((Primrec.list_map (Primrec.const (dirs 3)) hsh).of_eq fun _ => rfl)).to₂
  exact (Primrec.list_cons.comp (Primrec.const [0, 0, 0])
    (Primrec.list_flatMap Primrec.id hblk)).of_eq fun _ => rfl

theorem cellC_primrec : Primrec (fun x : ℕ × List ℤ × ℕ => cellC x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : ℕ × List ℤ × ℕ => List.ofFn fun i : Fin 3 =>
      (x.1 : ℤ) * x.2.1.getD i 0 + ((x.2.2 / x.1 ^ (i : ℕ) % x.1 : ℕ) : ℤ)) := by
    refine Primrec.list_ofFn fun i => ?_
    exact add_primrec.comp
      (mul_primrec.comp (natCast_primrec.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) (Primrec.const _)))
      (natCast_primrec.comp (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd)
          (nat_pow_primrec.comp Primrec.fst (Primrec.const _))) Primrec.fst))
  exact h.of_eq fun _ => rfl

theorem envC_primrec :
    Primrec (fun x : ℕ × List (PositionCode × ℕ) => envC x.1 x.2) := by
  have hcell : Primrec₂ (fun (y : (ℕ × List (PositionCode × ℕ)) × List ℤ) (k : ℕ) =>
      cellC y.1.1 y.2 k) :=
    (cellC_primrec.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hcells : Primrec₂ (fun (x : ℕ × List (PositionCode × ℕ)) (b : List ℤ) =>
      (List.range (x.1 ^ 3)).map (cellC x.1 b)) :=
    ((Primrec.list_map (Primrec.list_range.comp
      (nat_pow_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 3))) hcell).of_eq
        fun _ => rfl).to₂
  exact (Primrec.list_flatMap (blocksC_primrec.comp Primrec.snd) hcells).of_eq fun _ => rfl

theorem seedIdAt_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × List ℤ => seedIdAt x.1 x.2) := by
  have hsame : Primrec₂ (fun (x : CanonicalTargetCode 2 × List ℤ) (e : PositionCode × ℕ) =>
      samePos 2 ⟨e.1.coords, 0⟩ ⟨x.2, 0⟩) :=
    ((samePos_primrec 2).comp (Primrec.pair
      (mk_primrec.comp (positionCode_coords_primrec.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0))
      (mk_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)))).to₂
  have hstep : Primrec₂ (fun (x : CanonicalTargetCode 2 × List ℤ)
      (q : (PositionCode × ℕ) × Option (PositionCode × ℕ)) =>
      bif samePos 2 ⟨q.1.1.coords, 0⟩ ⟨x.2, 0⟩ then some q.1 else q.2) :=
    (Primrec.cond (hsame.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hfind := Primrec.list_foldr (f := fun x : CanonicalTargetCode 2 × List ℤ => x.1.seed)
    (g := fun _ => none) (codeSeed_primrec.comp Primrec.fst) (Primrec.const _) hstep
  have h := Primrec.option_map hfind (Primrec.snd.comp Primrec.snd).to₂
  refine h.of_eq fun x => ?_
  unfold seedIdAt
  rw [find?_eq_foldr]

variable {Label : Type v} [DecidableEq Label] {platform : TilePlatform 3 Label}

theorem symF_primrec (index : PlatformTileIndex platform) : Primrec (symF index) := by
  have hg := Primrec.dom_finite fun y : Option (Fin (index.tileCount + 1)) =>
    symF index (y.map Fin.val)
  have hcap : Primrec (fun o : Option ℕ => o.map (capId index)) :=
    Primrec.option_map Primrec.id ((capId_primrec index).comp Primrec.snd).to₂
  refine (hg.comp hcap).of_eq fun o => ?_
  cases o with
  | none => rfl
  | some t =>
      simp only [Option.map_some, symF]
      rw [decodeTileId_capId]

theorem symL_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × List ℤ => symL index x.1 x.2) := by
  have hlook : Primrec (fun x : List SeedPlacementCode × List ℤ =>
      lookupAt 3 x.1 ⟨x.2, 0⟩) :=
    (lookupAt_primrec 3).comp (Primrec.pair Primrec.fst
      (mk_primrec.comp Primrec.snd (Primrec.const 0)))
  have h := (symF_primrec index).comp
    (Primrec.option_map hlook (tileId_primrec.comp Primrec.snd).to₂)
  exact h.of_eq fun _ => rfl

theorem rankL_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : ℕ × List SeedPlacementCode × List ℤ => rankL index x.1 x.2.1 x.2.2) := by
  have hh : Primrec₂ (fun (x : ℕ × List SeedPlacementCode × List ℤ) (p : ℕ × ℕ) =>
      p.2 + symL index x.2.1 (cellC x.1 x.2.2 p.1) * (index.tileCount + 1) ^ p.1) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp
        ((symL_primrec index).comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (cellC_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd))))))
        (nat_pow_primrec.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd)))).to₂
  have h := Primrec.nat_rec' (f := fun x : ℕ × List SeedPlacementCode × List ℤ => x.1 ^ 3)
    (g := fun _ => 0) (nat_pow_primrec.comp Primrec.fst (Primrec.const 3)) (Primrec.const 0) hh
  exact h.of_eq fun _ => rfl

/-- **The realization test is primitive recursive.** -/
theorem accept_primrec (index : PlatformTileIndex platform)
    {mF : CanonicalTargetCode 2 → ℕ} {rowF : CanonicalTargetCode 2 → ℕ → Option ℕ}
    (hm : Primrec mF) (hrow : Primrec (fun x : CanonicalTargetCode 2 × ℕ => rowF x.1 x.2)) :
    Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      accept index (mF x.1) (rowF x.1) x.1 x.2) := by
  -- the per-target check, at y = (x, q)
  have hP : Primrec (fun y : (CanonicalTargetCode 2 × List SeedPlacementCode) × List ℤ =>
      decide (rowF y.1.1 (rankL index (mF y.1.1) y.1.2 (embedC y.2)) = seedIdAt y.1.1 y.2)) :=
    Primrec.eq.decide.comp
      (hrow.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        ((rankL_primrec index).comp (Primrec.pair (hm.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) (embedC_primrec.comp Primrec.snd))))))
      (seedIdAt_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hT : Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      targetsC x.1.seed) :=
    (Primrec.list_map (blocksC_primrec.comp (codeSeed_primrec.comp Primrec.fst))
      (code2_primrec.comp Primrec.snd).to₂).of_eq fun _ => rfl
  have hstep1 : Primrec₂ (fun (x : CanonicalTargetCode 2 × List SeedPlacementCode)
      (p : List ℤ × Bool) =>
      decide (rowF x.1 (rankL index (mF x.1) x.2 (embedC p.1)) = seedIdAt x.1 p.1) && p.2) :=
    (Primrec.and.comp (hP.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h1 := Primrec.list_foldr hT (Primrec.const true) hstep1
  -- the envelope check, at y = (x, e) and z = ((x, e), cell)
  have hE : Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      envC (mF x.1) x.1.seed) :=
    envC_primrec.comp (Primrec.pair (hm.comp Primrec.fst) (codeSeed_primrec.comp Primrec.fst))
  have hcodeE : Primrec (fun e : SeedPlacementCode => List.ofFn fun i : Fin 3 =>
      e.coords.getD i 0) :=
    Primrec.list_ofFn fun i => (Primrec.list_getD 0).comp coords_primrec (Primrec.const _)
  have hstep2 : Primrec₂ (fun (y : (CanonicalTargetCode 2 × List SeedPlacementCode) ×
      SeedPlacementCode) (p : List ℤ × Bool) =>
      decide (p.1 = List.ofFn fun i : Fin 3 => y.2.coords.getD i 0) || p.2) :=
    (Primrec.or.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
      (hcodeE.comp (Primrec.snd.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd)).to₂
  have hany := Primrec.list_foldr (hE.comp Primrec.fst) (Primrec.const false) hstep2
  have hstep3 : Primrec₂ (fun (x : CanonicalTargetCode 2 × List SeedPlacementCode)
      (p : SeedPlacementCode × Bool) =>
      (envC (mF x.1) x.1.seed).foldr (fun c acc =>
        decide (c = List.ofFn fun i : Fin 3 => p.1.coords.getD i 0) || acc) false && p.2) :=
    (Primrec.and.comp (hany.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h2 := Primrec.list_foldr Primrec.snd (Primrec.const true) hstep3
  refine (Primrec.and.comp h1 h2).of_eq fun x => ?_
  unfold accept
  simp only [all_eq_foldr, any_eq_foldr]

end

end BlockEnvelope

end Simulation

end Tile



end

-- source: Tile.Construction.Platform.ExecutableScale
section

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableScale

open Tile.Simulation

/-- Primitive recursion for natural exponentiation, independent of the sealed
compiler route. -/
theorem nat_pow_primrec :
    Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

attribute [local irreducible] Tile.Construction.Model.Scale.maxCounter

/-- Binary size is computed by a bounded greatest-power search. This proof
uses only the generic Mathlib arithmetic/computability interfaces. -/
theorem nat_size_primrec : Primrec (Nat.size : ℕ → ℕ) := by
  let p : ℕ → ℕ → Prop := fun n k => 2 ^ k ≤ n
  have hp : PrimrecRel p := by
    dsimp [p]
    exact Primrec.nat_le.comp₂
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂
        (Primrec.const 2) Primrec₂.right)
      Primrec₂.left
  have hgreatest : Primrec (fun n : ℕ => Nat.findGreatest (p n) n) :=
    Primrec.nat_findGreatest Primrec.id hp
  have hzero : PrimrecPred (fun n : ℕ => n = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  refine (Primrec.ite hzero (Primrec.const 0)
    (Primrec.nat_add.comp hgreatest (Primrec.const 1))).of_eq ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hbase : p n 0 := by
      dsimp [p]
      simpa using (Nat.one_le_iff_ne_zero.mpr hn)
    have hlow : 2 ^ Nat.findGreatest (p n) n ≤ n :=
      Nat.findGreatest_spec (m := 0) (n := n) (Nat.zero_le _)
        hbase
    have hlt : Nat.findGreatest (p n) n < Nat.size n :=
      (Nat.lt_size).2 hlow
    have hupper : Nat.size n ≤ Nat.findGreatest (p n) n + 1 := by
      apply (Nat.size_le).2
      by_contra hnot
      have hpow : 2 ^ (Nat.findGreatest (p n) n + 1) ≤ n :=
        Nat.le_of_not_gt hnot
      have hbound : Nat.findGreatest (p n) n + 1 ≤ n := by
        have hpow' : Nat.findGreatest (p n) n + 1 ≤
            2 ^ (Nat.findGreatest (p n) n + 1) := by
          induction Nat.findGreatest (p n) n with
          | zero => simp
          | succ k ih =>
              rw [Nat.pow_succ]
              omega
        omega
      exact Nat.findGreatest_is_greatest
        (Nat.lt_succ_self _) hbound hpow
    have hlower : Nat.findGreatest (p n) n + 1 ≤ Nat.size n :=
      Nat.succ_le_of_lt hlt
    have heq : Nat.findGreatest (p n) n + 1 = Nat.size n :=
      Nat.le_antisymm hlower hupper
    simp [hn, heq]

theorem passRows_primrec : Primrec Tile.Construction.Model.Scale.passRows := by
  change Primrec (fun n : ℕ => n + 14)
  exact Primrec.nat_add.comp Primrec.id (Primrec.const 14)

theorem wordLength_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2) := by
  have hn : Primrec (fun q : ℕ × ℕ × ℕ => q.1) :=
    Primrec.fst
  have hw : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hwh : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hn2 : Primrec (fun q : ℕ × ℕ × ℕ => q.1 ^ 2) :=
    nat_pow_primrec.comp hn (Primrec.const 2)
  have hbase : Primrec (fun q : ℕ × ℕ × ℕ =>
      4 * q.1 ^ 2 + 5 * q.1 + 4) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) hn2)
        (Primrec.nat_mul.comp (Primrec.const 5) hn))
      (Primrec.const 4)
  have hstored : Primrec (fun q : ℕ × ℕ × ℕ =>
      15 * (1 + 2 * q.2.1)) :=
    Primrec.nat_mul.comp (Primrec.const 15)
      (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 2) hw))
  have hbody : Primrec (fun q : ℕ × ℕ × ℕ =>
      4 * q.1 ^ 2 + 5 * q.1 + 4 +
        15 * (1 + 2 * q.2.1) + q.2.2 + 3) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp hbase hstored) hwh)
      (Primrec.const 3)
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    1 + 6 * (4 * q.1 ^ 2 + 5 * q.1 + 4 +
      15 * (1 + 2 * q.2.1) + q.2.2 + 3))
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 6) hbody)

theorem roundUp17_primrec : Primrec₂ Tile.Construction.Model.Scale.roundUp17 := by
  change Primrec (fun q : ℕ × ℕ =>
    q.1 + (q.2 + 16 * q.1) % 17)
  exact Primrec.nat_add.comp Primrec.fst
    (Primrec.nat_mod.comp
      (Primrec.nat_add.comp Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst))
      (Primrec.const 17))

theorem radius_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2) := by
  have hrows : Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.passRows q.1) :=
    passRows_primrec.comp Primrec.fst
  have harg : Primrec (fun q : ℕ × ℕ × ℕ =>
      32 * Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2 +
        17 * Tile.Construction.Model.Scale.passRows q.1 + 320) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 32) wordLength_primrec)
        (Primrec.nat_mul.comp (Primrec.const 17) hrows))
      (Primrec.const 320)
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    Tile.Construction.Model.Scale.roundUp17
      (32 * Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2 +
        17 * Tile.Construction.Model.Scale.passRows q.1 + 320) 6)
  exact roundUp17_primrec.comp harg (Primrec.const 6)

theorem pitch_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.pitch q.1 q.2.1 q.2.2) := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    Tile.Construction.Model.Scale.roundUp17
      (2 * Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2 + 210) 0)
  exact roundUp17_primrec.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) radius_primrec)
      (Primrec.const 210))
    (Primrec.const 0)

theorem height_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2) := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    (Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2 - 57) / 17)
  exact Primrec.nat_div.comp
    (Primrec.nat_sub.comp radius_primrec (Primrec.const 57))
    (Primrec.const 17)

theorem maxCounter_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.maxCounter q.1 q.2.1 q.2.2) := by
  have hvalue : Primrec (fun q : ℕ × ℕ × ℕ =>
      2 * Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2 + 1 -
        Tile.Construction.Model.Scale.passRows q.1) :=
    Primrec.nat_sub.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) height_primrec)
        (Primrec.const 1))
      (passRows_primrec.comp Primrec.fst)
  exact hvalue.of_eq
    (fun q => (Tile.Construction.Model.Scale.maxCounter_eq q.1 q.2.1 q.2.2).symm)

theorem widthStep_primrec : Primrec₂ Tile.Construction.Model.Scale.widthStep := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    (max 1 (Nat.size (Tile.Construction.Model.Scale.maxCounter q.1 q.2.1 q.2.2)),
      max 1 (Nat.size (Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2))))
  exact
    (Primrec.nat_max.comp (Primrec.const 1)
      (nat_size_primrec.comp maxCounter_primrec)).pair
    (Primrec.nat_max.comp (Primrec.const 1)
      (nat_size_primrec.comp height_primrec))

theorem trialWidth_primrec : Primrec Tile.Construction.Model.Scale.trialWidth := by
  change Primrec (fun n : ℕ => 20 + 2 * Nat.size n)
  exact Primrec.nat_add.comp (Primrec.const 20)
    (Primrec.nat_mul.comp (Primrec.const 2) nat_size_primrec)

theorem widths_primrec : Primrec Tile.Construction.Model.Scale.widths := by
  change Primrec (fun n : ℕ =>
    (Tile.Construction.Model.Scale.widthStep n)^[2 * Tile.Construction.Model.Scale.trialWidth n]
      ((1, 1) : ℕ × ℕ))
  exact Primrec.nat_iterate
    (Primrec.nat_mul.comp (Primrec.const 2) trialWidth_primrec)
    (Primrec.const ((1, 1) : ℕ × ℕ))
    widthStep_primrec

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch

theorem scaleR5_primrec : Primrec Tile.Construction.Model.Scale.scaleR5 := by
  change Primrec (fun n : ℕ =>
    Tile.Construction.Model.Scale.pitch n (Tile.Construction.Model.Scale.widths n).1
        (Tile.Construction.Model.Scale.widths n).2)
  have hpair : Primrec (fun n : ℕ => (n, Tile.Construction.Model.Scale.widths n)) :=
    Primrec.id.pair widths_primrec
  have hcomp := pitch_primrec.comp hpair
  exact hcomp

attribute [local irreducible] Tile.Construction.Model.Scale.scaleR5

/-- Extract the target-tile count using the installed canonical encoding. -/
theorem tilesLength_primrec :
    Primrec (fun code : CanonicalTargetCode 2 => code.tiles.length) := by
  have hcode : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have htiles : Primrec (fun code : CanonicalTargetCode 2 =>
      (CanonicalTargetCode.equivData 2 code).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hcode)
  exact Primrec.list_length.comp htiles

theorem scalePred_primrec : Primrec scalePred := by
  change Primrec (fun code : CanonicalTargetCode 2 =>
    Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1)
  exact Primrec.nat_sub.comp
    (scaleR5_primrec.comp tilesLength_primrec) (Primrec.const 1)

end Tile.Construction.Platform.ExecutableScale



end

-- source: Tile.Construction.Native.ExecutableDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Simulation.BoundedLengthSearch (firstBelow firstBelow_primrec)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem centreAt_primrec : Primrec centreAt := index.readSymbol_primrec _ _

theorem sideAt_primrec : Primrec sideAt := index.readSymbol_primrec _ _

theorem takeAt_primrec : Primrec₂ takeAt :=
  ((Primrec.list_getD false).comp
    ((index.readSymbol_primrec [] takeVec).comp Primrec.snd) Primrec.fst).to₂

theorem passAt_primrec : Primrec₂ passAt :=
  ((Primrec.list_getD false).comp
    ((index.readSymbol_primrec [] passVec).comp Primrec.snd) Primrec.fst).to₂

/-- Integer form of a cell index. -/
theorem cellIndex_coe {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) :
    ((cellIndex o : ℕ) : ℤ) =
      ((o 0 : ℕ) : ℤ) + ((o 1 : ℕ) : ℤ) * (Tile.Construction.Model.Scale.scaleR5 n : ℤ) +
        ((o 2 : ℕ) : ℤ) * (Tile.Construction.Model.Scale.scaleR5 n : ℤ) ^ 2 := by
  unfold cellIndex
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  have hs : ((Tile.Construction.Model.Repr.blockScale n : ℕ)) =
      Tile.Construction.Model.Scale.scaleR5 n := rfl
  push_cast [hs]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  try ring

/-- A cell index from its three natural coordinates. -/
theorem cellIndex_eq {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n))
    {c0 c1 c2 : ℕ} (h0 : ((o 0 : ℕ) : ℤ) = c0) (h1 : ((o 1 : ℕ) : ℤ) = c1)
    (h2 : ((o 2 : ℕ) : ℤ) = c2) :
    cellIndex o = c0 + c1 * Tile.Construction.Model.Scale.scaleR5 n + c2 *
        Tile.Construction.Model.Scale.scaleR5 n ^ 2 := by
  have h := cellIndex_coe o
  rw [h0, h1, h2] at h
  exact_mod_cast h

theorem halfScale_eq (n : ℕ) : Tile.Construction.Model.Repr.halfScale n = (half n : ℤ) := rfl

theorem half_ge (n : ℕ) : 170 ≤ half n := by
  have h := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold half
  omega

theorem centreIdx_eq (n : ℕ) : centreIdx n = centreFormula n := by
  unfold centreIdx centreFormula Tile.Construction.Model.Repr.centerOff
  have hh := half_ge n
  have hs : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 * (half n : ℤ) := by
    have := Tile.Construction.Select.Sites.scale_eq_two_half n
    rw [halfScale_eq] at this
    exact this
  have hcoord : ∀ i : Fin 3,
      (((Tile.Construction.Model.Repr.blockOff n (Tile.Construction.Race.Generated.cellPos
          Tile.Construction.Race.Race.centreCell)
        i : Fin _) : ℕ) : ℤ) =
        (half n : ℤ) + (Tile.Construction.Race.Generated.cellPos
            Tile.Construction.Race.Race.centreCell) i := by
    intro i
    rw [Tile.Construction.Select.Sites.blockOff_coe, halfScale_eq]
    have hsc : Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
    rw [hsc]
    have hz : (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) i =
        0 ∨
        (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) i =
            -14 := by
      fin_cases i
      · left; rfl
      · left; rfl
      · right; rfl
    rcases hz with hz | hz <;> rw [hz] <;> apply Int.emod_eq_of_lt <;> omega
  apply cellIndex_eq
  · rw [hcoord 0]; change (half n : ℤ) + 0 = _; simp
  · rw [hcoord 1]; change (half n : ℤ) + 0 = _; simp
  · rw [hcoord 2]; change (half n : ℤ) + (-14) = _; omega

theorem commitNative_coords (n k : ℕ) :
    Tile.Construction.Select.Sites.commitNative n k 0 =
        -(32 * (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) + 17) + 32 * (bitOf n k : ℤ) ∧
      Tile.Construction.Select.Sites.commitNative n k 1 =
          -(Tile.Construction.Model.Scale.radiusR5 n : ℤ) + 1 + 16 ∧
      Tile.Construction.Select.Sites.commitNative n k 2 = 0 := by
  refine ⟨rfl, rfl, rfl⟩

theorem stationIdx_eq (n d k : ℕ) : stationIdx n d k = stationFormula n d k := by
  unfold stationIdx stationFormula
  by_cases hdk : d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n
  · rw [dif_pos hdk, decide_eq_true hdk, cond_true]
    have hd4 : d < 4 := hdk.1
    have hb := Tile.Construction.Select.Sites.station_bounded n ⟨d, hdk.1⟩ k hdk.2
    have hcoord : ∀ i : Fin 3,
        (((Tile.Construction.Select.Sites.station n ⟨d, hdk.1⟩ k i : Fin _) : ℕ) : ℤ) =
          (half n : ℤ) + Tile.Construction.Select.Sites.rotQn d
              (Tile.Construction.Select.Sites.commitNative n k) i := by
      intro i
      unfold Tile.Construction.Select.Sites.station
      rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb, halfScale_eq]
    obtain ⟨hx, hy, hz⟩ := commitNative_coords n k
    have hbn := Tile.Construction.Select.Sites.commitNative_bounded n k hdk.2
    have hbx := hbn 0
    have hby := hbn 1
    rw [hx, halfScale_eq] at hbx
    rw [hy, halfScale_eq] at hby
    have hrz : Tile.Construction.Select.Sites.rotQn d (Tile.Construction.Select.Sites.commitNative n
        k) 2 = 0 := by
      rw [Tile.Construction.Select.Sites.rotQn_z]; exact hz
    apply cellIndex_eq
    · rw [hcoord 0]
      interval_cases d
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationX n 0 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + 32 * bitOf n k - (32 *
            Tile.Construction.Model.Scale.wordLengthR5 n + 17) : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationX n 1 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + 17 - Tile.Construction.Model.Scale.radiusR5 n : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationX n 2 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + (32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17) -
            32 * bitOf n k : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationX n 3 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + Tile.Construction.Model.Scale.radiusR5 n - 17 : ℕ) : ℤ)
        omega
    · rw [hcoord 1]
      interval_cases d
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationY n 0 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + 17 - Tile.Construction.Model.Scale.radiusR5 n : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationY n 1 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + (32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17) -
            32 * bitOf n k : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationY n 2 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + Tile.Construction.Model.Scale.radiusR5 n - 17 : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + - -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationY n 3 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + 32 * bitOf n k - (32 *
            Tile.Construction.Model.Scale.wordLengthR5 n + 17) : ℕ) : ℤ)
        omega
    · rw [hcoord 2, hrz]; simp
  · rw [dif_neg hdk, decide_eq_false hdk]
    rfl

section Agreement

variable (code : CanonicalTargetCode 2)
  (B : Blocks.Content 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (TileType 3 (GluePort String)))
  (hB : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet B)

end Agreement

theorem bitOf_primrec : Primrec₂ bitOf := by
  have hw : Primrec (fun n : ℕ => (Tile.Construction.Model.Scale.widths n).1) :=
    Primrec.fst.comp Tile.Construction.Platform.ExecutableScale.widths_primrec
  change Primrec (fun p : ℕ × ℕ => bitOf p.1 p.2)
  unfold bitOf Tile.Construction.Select.Sites.siteBit
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 131)
          (Primrec.nat_mul.comp (Primrec.const 180) (hw.comp Primrec.fst)))
        (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 6)
        (Primrec.nat_div.comp Primrec.snd Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.nat_div.comp Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst))))

theorem wordLengthR5_primrec : Primrec Tile.Construction.Model.Scale.wordLengthR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.wordLength n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.wordLengthR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.wordLength_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem radiusR5_primrec : Primrec Tile.Construction.Model.Scale.radiusR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.radius n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.radiusR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.radius_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem heightR5_primrec : Primrec Tile.Construction.Model.Scale.heightR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.height n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.heightR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.height_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem half_primrec : Primrec half :=
  Primrec.nat_div.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec (Primrec.const 2)

theorem centreIdx_primrec : Primrec centreIdx := by
  have hs := Tile.Construction.Platform.ExecutableScale.scaleR5_primrec
  have hpow := PlatformTileIndex.nat_pow_primrec
  refine Primrec.of_eq ?_ fun n => (centreIdx_eq n).symm
  unfold centreFormula
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp half_primrec (Primrec.nat_mul.comp half_primrec hs))
    (Primrec.nat_mul.comp (Primrec.nat_sub.comp half_primrec (Primrec.const 14))
      (hpow.comp hs (Primrec.const 2)))

/-- The station index as a function of `(n, d, k)`. -/
theorem stationIdx_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ => stationIdx q.1 q.2.1 q.2.2) := by
  refine Primrec.of_eq ?_ fun q => (stationIdx_eq q.1 q.2.1 q.2.2).symm
  have hn : Primrec (fun q : ℕ × ℕ × ℕ => q.1) := Primrec.fst
  have hd : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hh : Primrec (fun q : ℕ × ℕ × ℕ => half q.1) := half_primrec.comp hn
  have hs : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Model.Scale.scaleR5 q.1) :=
    Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp hn
  have hX : Primrec (fun q : ℕ × ℕ × ℕ => 32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 +
      17) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 32)
      (wordLengthR5_primrec.comp hn)) (Primrec.const 17)
  have hB : Primrec (fun q : ℕ × ℕ × ℕ => 32 * bitOf q.1 q.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 32) (bitOf_primrec.comp hn hk)
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Model.Scale.radiusR5 q.1) :=
    radiusR5_primrec.comp hn
  have hd0 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 0)) :=
    Primrec.eq.decide.comp hd (Primrec.const 0)
  have hd1 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 1)) :=
    Primrec.eq.decide.comp hd (Primrec.const 1)
  have hd2 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 2)) :=
    Primrec.eq.decide.comp hd (Primrec.const 2)
  have hBX : Primrec (fun q : ℕ × ℕ × ℕ =>
      half q.1 + 32 * bitOf q.1 q.2.2 - (32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 +
          17)) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh hB) hX
  have hXB : Primrec (fun q : ℕ × ℕ × ℕ =>
      half q.1 + (32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 + 17) - 32 *
          bitOf q.1 q.2.2) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh hX) hB
  have h17a : Primrec (fun q : ℕ × ℕ × ℕ => half q.1 + 17 -
      Tile.Construction.Model.Scale.radiusR5 q.1) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh (Primrec.const 17)) ha
  have ha17 : Primrec (fun q : ℕ × ℕ × ℕ => half q.1 + Tile.Construction.Model.Scale.radiusR5 q.1 -
      17) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh ha) (Primrec.const 17)
  have hSX : Primrec (fun q : ℕ × ℕ × ℕ => stationX q.1 q.2.1 q.2.2) := by
    unfold stationX
    exact Primrec.cond hd0 hBX (Primrec.cond hd1 h17a (Primrec.cond hd2 hXB ha17))
  have hSY : Primrec (fun q : ℕ × ℕ × ℕ => stationY q.1 q.2.1 q.2.2) := by
    unfold stationY
    exact Primrec.cond hd0 h17a (Primrec.cond hd1 hXB (Primrec.cond hd2 ha17 hBX))
  have hcount : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Select.Sites.siteCount q.1) := by
    unfold Tile.Construction.Select.Sites.siteCount
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hn) hn
  have hguard : Primrec (fun q : ℕ × ℕ × ℕ =>
      decide (q.2.1 < 4 ∧ q.2.2 < Tile.Construction.Select.Sites.siteCount q.1)) := by
    have h1 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 < 4)) :=
      Primrec.nat_lt.decide.comp hd (Primrec.const 4)
    have h2 : Primrec (fun q : ℕ × ℕ × ℕ =>
        decide (q.2.2 < Tile.Construction.Select.Sites.siteCount q.1)) :=
      Primrec.nat_lt.decide.comp hk hcount
    refine (Primrec.and.comp h1 h2).of_eq ?_
    intro q
    simp [Bool.decide_and]
  unfold stationFormula
  exact Primrec.cond hguard
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hSX (Primrec.nat_mul.comp hSY hs))
      (Primrec.nat_mul.comp hh
        (PlatformTileIndex.nat_pow_primrec.comp hs (Primrec.const 2))))
    (Primrec.const 0)

theorem allBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {k : α → ℕ} (hP : Primrec₂ P) (hk : Primrec k) :
    Primrec (fun a => allBelow (P a) (k a)) := by
  unfold allBelow
  exact Primrec.list_foldr (Primrec.list_range.comp hk) (Primrec.const true)
    (Primrec.and.comp (hP.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Commitment as a function of `((n, d, rank), k)`. -/
theorem commitB_primrec :
    Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => commitB p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hsymAt : ∀ {β : Type} [Primcodable β] {n d r k : β → ℕ},
      Primrec n → Primrec d → Primrec r → Primrec k →
        Primrec (fun b => index.symbolAt (r b) (stationIdx (n b) (d b) (k b))) := by
    intro β _ n d r k hn hd hr hk
    exact index.symbolAt_primrec.comp hr
      (stationIdx_primrec.comp (Primrec.pair hn (Primrec.pair hd hk)))
  have htake : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      takeAt p.1.2.1 (index.symbolAt p.1.2.2 (stationIdx p.1.1 p.1.2.1 p.2))) :=
    takeAt_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (hsymAt (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hpass : Primrec₂ (fun (p : (ℕ × ℕ × ℕ) × ℕ) (j : ℕ) =>
      passAt p.1.2.1 (index.symbolAt p.1.2.2 (stationIdx p.1.1 p.1.2.1 j))) :=
    (passAt_primrec.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (hsymAt (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)).to₂
  have hall : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      allBelow (fun j => passAt p.1.2.1 (index.symbolAt p.1.2.2
        (stationIdx p.1.1 p.1.2.1 j))) p.2) :=
    allBelow_primrec hpass Primrec.snd
  exact Primrec.and.comp htake hall

/-- The decoder on table ranks as a function of `((n, seedId), rank)`. -/
theorem decodeRank_primrec :
    Primrec (fun x : (ℕ × ℕ) × ℕ => decodeRank x.1.1 x.1.2 x.2) := by
  have hn : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hseed : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2) := Primrec.snd
  have hc : Primrec (fun x : (ℕ × ℕ) × ℕ => index.symbolAt x.2 (centreIdx x.1.1)) :=
    index.symbolAt_primrec.comp hr (centreIdx_primrec.comp hn)
  have hfirst : Primrec₂ (fun (x : (ℕ × ℕ) × ℕ) (d : ℕ) =>
      (firstBelow (commitB x.1.1 d x.2) (Tile.Construction.Select.Sites.siteCount x.1.1)).map
        (· % x.1.1)) := by
    have hq : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ => (y.1.1.1, y.2, y.1.2)) :=
      Primrec.pair (hn.comp Primrec.fst)
        (Primrec.pair Primrec.snd (hr.comp Primrec.fst))
    have hcount : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        Tile.Construction.Select.Sites.siteCount y.1.1.1) := by
      unfold Tile.Construction.Select.Sites.siteCount
      exact Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (hn.comp Primrec.fst)) (hn.comp Primrec.fst)
    have hfb : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        firstBelow (commitB y.1.1.1 y.2 y.1.2) (Tile.Construction.Select.Sites.siteCount
            y.1.1.1)) :=
      firstBelow_primrec
        (commitB_primrec.comp (Primrec.pair (hq.comp Primrec.fst) Primrec.snd)).to₂ hcount
    exact (Primrec.option_map hfb
      (Primrec.nat_mod.comp Primrec.snd
        (hn.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
  unfold decodeRank
  exact Primrec.cond (centreAt_primrec.comp hc)
    (Primrec.option_some.comp hseed)
    (Primrec.option_casesOn (sideAt_primrec.comp hc) (Primrec.const none) hfirst)

theorem seedId_primrec : Primrec seedId := by
  change Primrec (fun code : CanonicalTargetCode 2 => (code.seed.head?.getD (⟨[]⟩, 0)).2)
  have hcode : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hcode))
  exact Primrec.snd.comp
    (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
        (Primrec.const ((⟨[]⟩ : PositionCode), 0)))

/-- **The row generator is primitive recursive** in the target code and the
table rank. -/
theorem row_primrec : Primrec₂ row := by
  change Primrec (fun p : CanonicalTargetCode 2 × ℕ =>
    decodeRank p.1.tiles.length (seedId p.1) p.2)
  exact (decodeRank_primrec.comp
    (Primrec.pair
      (Primrec.pair (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp
          Primrec.fst)
        (seedId_primrec.comp Primrec.fst))
      Primrec.snd))

end

end Tile.Construction.Native.ExecutableDecoder



end

-- source: Tile.Construction.Seed.WordsPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.WordsPrimrec

open Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Construction.Seed.CarriedWordPrimrec

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.Construction.Select.SiteIndex (bits)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Model.Scale.scaleR5

theorem paddedBitsLE_eq (w : ℕ) : ∀ v : ℕ,
    Tile.Construction.Model.Params.paddedBitsLE w v = (List.range w).map fun j => v / 2 ^ j % 2 ==
        1 := by
  induction w with
  | zero => intro v; rfl
  | succ w ih =>
      intro v
      change (v % 2 == 1) :: Tile.Construction.Model.Params.paddedBitsLE w (v / 2) = _
      rw [ih (v / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro j _
        change (v / 2 / 2 ^ j % 2 == 1) = (v / 2 ^ (j + 1) % 2 == 1)
        rw [pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem paddedBitsLE_primrec : Primrec₂ Tile.Construction.Model.Params.paddedBitsLE := by
  have h : Primrec₂ (fun w v : ℕ => (List.range w).map fun j => v / 2 ^ j % 2 == 1) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.beq.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (BoundedLengthSearch.nat_pow_primrec.comp (Primrec.const 2) Primrec.snd))
          (Primrec.const 2))
        (Primrec.const 1)).to₂).to₂
  exact h.of_eq fun w v => (paddedBitsLE_eq w v).symm

theorem hgt_primrec : Primrec hgt := Tile.Construction.Native.ExecutableDecoder.heightR5_primrec

theorem seedCounters_eq (n : ℕ) : seedCounters n =
    [2 * hgt n + 1 - Tile.Construction.Model.Scale.passRows n, 2, 0, 0, 0,
      hgt n - Tile.Construction.Model.Scale.passRows n + 1, hgt n + 4, 2, 0, 0,
      hgt n - Tile.Construction.Model.Scale.passRows n + 3, 3, 3, hgt n + 15, 2] := rfl

theorem seedCounters_primrec : Primrec seedCounters := by
  have hh := hgt_primrec
  have hR := Tile.Construction.Platform.ExecutableScale.passRows_primrec
  have c : ∀ k : ℕ, Primrec (fun _ : ℕ => k) := fun k => Primrec.const k
  have e1 : Primrec (fun n => 2 * hgt n + 1 - Tile.Construction.Model.Scale.passRows n) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) hh) (c 1)) hR
  have e2 : Primrec (fun n => hgt n - Tile.Construction.Model.Scale.passRows n + 1) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp hh hR) (c 1)
  have e3 : Primrec (fun n => hgt n + 4) := Primrec.nat_add.comp hh (c 4)
  have e4 : Primrec (fun n => hgt n - Tile.Construction.Model.Scale.passRows n + 3) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp hh hR) (c 3)
  have e5 : Primrec (fun n => hgt n + 15) := Primrec.nat_add.comp hh (c 15)
  have cons : ∀ {f : ℕ → ℕ} {g : ℕ → List ℕ}, Primrec f → Primrec g →
      Primrec (fun n => f n :: g n) := fun hf hg => Primrec.list_cons.comp hf hg
  refine (cons e1 (cons (c 2) (cons (c 0) (cons (c 0) (cons (c 0)
    (cons e2 (cons e3 (cons (c 2) (cons (c 0) (cons (c 0)
    (cons e4 (cons (c 3) (cons (c 3) (cons e5 (cons (c 2)
      (Primrec.const [])))))))))))))))).of_eq fun n => ?_
  rw [seedCounters_eq]

theorem seedCB_primrec : Primrec seedCB := by
  have hw : Primrec (fun p : ℕ × ℕ => (Tile.Construction.Model.Scale.widths p.1).1) :=
    Primrec.fst.comp (Tile.Construction.Platform.ExecutableScale.widths_primrec.comp Primrec.fst)
  have hb := paddedBitsLE_primrec.comp hw Primrec.snd
  have hm := Primrec.list_map hb (Primrec.pair Primrec.snd Primrec.snd).to₂
  have hall := Primrec.list_map seedCounters_primrec hm.to₂
  unfold seedCB
  exact hall

theorem seedProbe_primrec : Primrec seedProbe := by
  unfold seedProbe
  have hcomp := paddedBitsLE_primrec.comp
    (Primrec.snd.comp Tile.Construction.Platform.ExecutableScale.widths_primrec) hgt_primrec
  exact hcomp

theorem headTileId_primrec : Primrec headTileId := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  refine (Primrec.snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
    (Primrec.const ((⟨[]⟩ : PositionCode), 0)))).of_eq fun code => ?_
  unfold headTileId
  cases code.seed <;> rfl

theorem seedMarks_primrec :
    Primrec (fun p : ℕ × Fin 4 => seedMarks p.1 p.2) :=
  (marksEquiv_symm_primrec.comp (Primrec.pair (Primrec.const none)
    (Primrec.pair (Primrec.const none) (Primrec.pair (Primrec.const none)
      (Primrec.pair (Primrec.option_some.comp Primrec.id)
        (Primrec.pair (Primrec.const none) (Primrec.const none))))))).of_eq fun _ => rfl

theorem seedWordRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 =>
      seedWordRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hrender : Primrec (fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 =>
      render (seedContentRaw x.1 x.2.1) (seedMarks x.2.2.1 x.2.2.2)) :=
    render_primrec (c := fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 => seedContentRaw x.1 x.2.1)
      (mk := fun x => seedMarks x.2.2.1 x.2.2.2)
      (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp Primrec.fst)
      (Primrec.const (false, false))
      (seedCB_primrec.comp (Primrec.fst.comp Primrec.snd))
      (codeTabRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (seedProbe_primrec.comp (Primrec.fst.comp Primrec.snd))
      (seedMarks_primrec.comp (Primrec.snd.comp Primrec.snd))
  unfold seedWordRaw bits
  exact Primrec.list_cons.comp (Primrec.const true)
    (flatMap_sym_primrec Tile.Construction.Select.Select.encF hrender)

theorem wordsRaw_primrec : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 => wordsRaw x.1 x.2) := by
  have harg : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 =>
      (x.1, x.1.tiles.length, headTileId x.1 + 1, sideIdx x.2)) :=
    Primrec.pair Primrec.fst (Primrec.pair
      (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp Primrec.fst)
      (Primrec.pair (Primrec.nat_add.comp (headTileId_primrec.comp Primrec.fst) (Primrec.const 1))
        ((Primrec.dom_finite sideIdx).comp Primrec.snd)))
  have hcomp := seedWordRaw_primrec.comp harg
  exact hcomp.of_eq fun x => by unfold wordsRaw; rfl

theorem any_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.any p = l.foldr (fun a acc => p a || acc) false
  | [] => rfl
  | a :: l => by rw [List.any_cons, List.foldr_cons, any_eq_foldr p l]

theorem maskRaw_primrec : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 => maskRaw x.1 x.2) := by
  have htab : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 =>
      codeTabRaw x.1 (headTileId x.1 + 1) (sideIdx x.2)) :=
    codeTabRaw_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.nat_add.comp (headTileId_primrec.comp Primrec.fst) (Primrec.const 1))
      ((Primrec.dom_finite sideIdx).comp Primrec.snd)))
  refine (Primrec.list_foldr htab (Primrec.const false)
    (Primrec.or.comp
      (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const Mark.n)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => ?_
  unfold maskRaw
  rw [any_eq_foldr]
  rfl

end Tile.Construction.Seed.WordsPrimrec



end

-- source: Tile.Construction.Native.SeedPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedPrimrec

open Tile.Geometry Tile.Simulation

open Tile.Simulation.IntPrimrec

open Tile.Construction.Seed.Columns (Entry colTemplate)

open Tile.Construction.Seed.MacroSeedCensus (laneX laneY)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Native.SeedRaw

open Tile.Construction.Seed.WordsPrimrec

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

theorem entryEquiv_primrec : Primrec entryEquiv := Primrec.of_equiv

theorem entry_x_primrec : Primrec Entry.x :=
  (Primrec.fst.comp entryEquiv_primrec).of_eq fun _ => rfl

theorem entry_y_primrec : Primrec Entry.y :=
  (Primrec.fst.comp (Primrec.snd.comp entryEquiv_primrec)).of_eq fun _ => rfl

theorem entry_z_primrec : Primrec Entry.z :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp entryEquiv_primrec))).of_eq fun _ => rfl

theorem centreK_primrec : Primrec centreK := Primrec.dom_finite _

theorem laneY_primrec : Primrec laneY :=
  (sub_primrec.comp (sub_primrec.comp
    (natCast_primrec.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec)
    (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.radiusR5_primrec))
    (Primrec.const 55)).of_eq fun _ => rfl

theorem laneX_primrec : Primrec laneX :=
  (neg_primrec.comp (add_primrec.comp
    (mul_primrec.comp (Primrec.const 32)
      (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.wordLengthR5_primrec))
    (Primrec.const 58))).of_eq fun _ => rfl

attribute [local irreducible] laneY laneX northT westT Tile.Construction.Model.Scale.scaleR5
    Tile.Construction.Model.Scale.wordLengthR5
  Tile.Construction.Model.Scale.radiusR5 Tile.Construction.Model.Scale.heightR5

theorem northT_primrec : Primrec (fun p : ℕ × ℕ => northT p.1 p.2) := by
  have hc : Primrec (fun p : ℕ × ℕ => decide ((p.2 : ℤ) + 1 = laneY p.1)) :=
    Primrec.eq.decide.comp (add_primrec.comp (natCast_primrec.comp Primrec.snd) (Primrec.const 1))
      (laneY_primrec.comp Primrec.fst)
  refine (Primrec.cond hc (Primrec.const turnE) (Primrec.const northE)).of_eq fun p => ?_
  unfold northT
  by_cases h : (p.2 : ℤ) + 1 = laneY p.1 <;> simp [h]

theorem westT_primrec : Primrec (fun p : ℕ × ℕ => westT p.1 p.2) := by
  have hc : Primrec (fun p : ℕ × ℕ => decide ((p.2 : ℤ) + 1 = -laneX p.1)) :=
    Primrec.eq.decide.comp (add_primrec.comp (natCast_primrec.comp Primrec.snd) (Primrec.const 1))
      (neg_primrec.comp (laneX_primrec.comp Primrec.fst))
  refine (Primrec.cond hc (Primrec.const cornerE) (Primrec.const westE)).of_eq fun p => ?_
  unfold westT
  by_cases h : (p.2 : ℤ) + 1 = -laneX p.1 <;> simp [h]

theorem laneK_primrec : Primrec laneK := by
  have hj : Primrec (fun p : ℕ × ℕ => (p.2 : ℤ)) := natCast_primrec.comp Primrec.snd
  have hY : Primrec (fun p : ℕ × ℕ => laneY p.1) := laneY_primrec.comp Primrec.fst
  have hX : Primrec (fun p : ℕ × ℕ => laneX p.1) := laneX_primrec.comp Primrec.fst
  have hnorth : Primrec (fun p : ℕ × ℕ =>
      (((0 : ℤ), (p.2 : ℤ) + 1, (-32 : ℤ)), northT p.1 p.2)) :=
    Primrec.pair (Primrec.pair (Primrec.const 0)
      (Primrec.pair (add_primrec.comp hj (Primrec.const 1)) (Primrec.const (-32)))) northT_primrec
  have hwest : Primrec (fun p : ℕ × ℕ =>
      ((-((p.2 : ℤ) + 1), laneY p.1, (-32 : ℤ)), westT p.1 p.2)) :=
    Primrec.pair (Primrec.pair (neg_primrec.comp (add_primrec.comp hj (Primrec.const 1)))
      (Primrec.pair hY (Primrec.const (-32)))) westT_primrec
  have hriser : Primrec (fun p : ℕ × ℕ => ((laneX p.1, laneY p.1, -31 + (p.2 : ℤ)), riserE)) :=
    Primrec.pair (Primrec.pair hX (Primrec.pair hY (add_primrec.comp (Primrec.const (-31)) hj)))
      (Primrec.const riserE)
  have hr1 : Primrec (fun n : ℕ => List.range (laneY n).toNat) :=
    Primrec.list_range.comp (toNat_primrec.comp laneY_primrec)
  have hr2 : Primrec (fun n : ℕ => List.range (-laneX n).toNat) :=
    Primrec.list_range.comp (toNat_primrec.comp (neg_primrec.comp laneX_primrec))
  have hr3 : Primrec (fun _ : ℕ => List.range 38) := Primrec.const _
  have h1 := Primrec.list_map hr1 hnorth.to₂
  have h2 := Primrec.list_map hr2 hwest.to₂
  have h3 := Primrec.list_map hr3 hriser.to₂
  have hall := Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3
  exact hall.of_eq fun n => by unfold laneK; rfl

theorem resOriginT_primrec : Primrec resOriginT := by
  unfold resOriginT
  refine Primrec.pair (neg_primrec.comp (add_primrec.comp
    (mul_primrec.comp (Primrec.const 32)
      (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.wordLengthR5_primrec))
          (Primrec.const 17)))
    (Primrec.pair ?_ (Primrec.const 0))
  exact add_primrec.comp
    ((natCast_primrec.comp
        (Primrec.nat_div.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec
      (Primrec.const 2))).of_eq fun _ => rfl) (Primrec.const 97)

theorem branchTemplates_primrec :
    Primrec (fun t : Bool × Bool × Bool => branchTemplates t.1 t.2.1 t.2.2) :=
  Primrec.dom_finite _

theorem colTemplate_primrec :
    Primrec (fun p : List Bool × ℕ => colTemplate branchTemplates p.1 p.2) := by
  unfold colTemplate
  exact branchTemplates_primrec.comp (Primrec.pair
    ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)
    (Primrec.pair (Primrec.beq.comp Primrec.snd (Primrec.const 0))
      (Primrec.beq.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
        (Primrec.list_length.comp Primrec.fst))))

theorem resK_primrec : Primrec₂ resK := by
  have hO : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry => resOriginT y.1.1.1) :=
    resOriginT_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry => ((y.1.2 : ℕ) : ℤ)) :=
    natCast_primrec.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).1 + (32 * (y.1.2 : ℤ) + y.2.x)) :=
    add_primrec.comp (Primrec.fst.comp hO)
      (add_primrec.comp (mul_primrec.comp (Primrec.const 32) hi)
        (entry_x_primrec.comp Primrec.snd))
  have hy : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).2.1 + y.2.y) :=
    add_primrec.comp (Primrec.fst.comp (Primrec.snd.comp hO)) (entry_y_primrec.comp Primrec.snd)
  have hz : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).2.2 + y.2.z) :=
    add_primrec.comp (Primrec.snd.comp (Primrec.snd.comp hO)) (entry_z_primrec.comp Primrec.snd)
  have hcell : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (((resOriginT y.1.1.1).1 + (32 * (y.1.2 : ℤ) + y.2.x), (resOriginT y.1.1.1).2.1 + y.2.y,
        (resOriginT y.1.1.1).2.2 + y.2.z), y.2)) :=
    Primrec.pair (Primrec.pair hx (Primrec.pair hy hz)) Primrec.snd
  have hcolT : Primrec (fun x : (ℕ × List Bool) × ℕ => colTemplate branchTemplates x.1.2 x.2) :=
    colTemplate_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hcol := Primrec.list_map hcolT hcell.to₂
  have hr : Primrec (fun p : ℕ × List Bool => List.range p.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  have hall := Primrec.list_flatMap hr hcol.to₂
  exact (hall.of_eq fun p => by unfold resK; rfl :
    Primrec fun p : ℕ × List Bool => resK p.1 p.2)

theorem pieceK_primrec : Primrec₂ pieceK :=
  (Primrec.list_append.comp (laneK_primrec.comp Primrec.fst) resK_primrec).to₂

theorem keyedRel_primrec :
    Primrec (fun x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool) =>
      keyedRel x.1 x.2.1 x.2.2) := by
  have hcentre : Primrec (fun x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool) =>
      (centreK x.2.1).map (fun c => (c.1, (0 : Fin 4), c.2))) :=
    Primrec.list_map (centreK_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.const 0) (Primrec.snd.comp Primrec.snd))).to₂
  -- y = (x, k)
  have hmask : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      y.1.2.1 y.2) := Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hword : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      y.1.2.2 y.2) := Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hpiece : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      (pieceK y.1.1 (y.1.2.2 y.2)).map (fun c => (c.1, y.2, c.2))) :=
    Primrec.list_map (pieceK_primrec.comp (Primrec.fst.comp Primrec.fst) hword)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  have hside : Primrec₂ (fun (x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) (k : Fin 4) =>
      if x.2.1 k then (pieceK x.1 (x.2.2 k)).map (fun c => (c.1, k, c.2)) else []) :=
    (Primrec.ite (Primrec.eq.comp hmask (Primrec.const true)) hpiece
      (Primrec.const [])).to₂
  unfold keyedRel
  exact Primrec.list_append.comp hcentre
    (Primrec.list_flatMap (Primrec.const (List.finRange 4)) hside)

theorem rhoT_primrec : Primrec₂ rhoT := by
  have h : ∀ k : Fin 4, Primrec (rhoT k) := by
    intro k
    have h1 : Primrec (fun t : ℤ × ℤ × ℤ => t.1) := Primrec.fst
    have h2 : Primrec (fun t : ℤ × ℤ × ℤ => t.2.1) := Primrec.fst.comp Primrec.snd
    have h3 : Primrec (fun t : ℤ × ℤ × ℤ => t.2.2) := Primrec.snd.comp Primrec.snd
    fin_cases k
    · exact (Primrec.pair h1 (Primrec.pair h2 h3)).of_eq fun _ => rfl
    · exact (Primrec.pair (neg_primrec.comp h2) (Primrec.pair h1 h3)).of_eq fun _ => rfl
    · exact (Primrec.pair (neg_primrec.comp h1)
        (Primrec.pair (neg_primrec.comp h2) h3)).of_eq fun _ => rfl
    · exact (Primrec.pair h2 (Primrec.pair (neg_primrec.comp h1) h3)).of_eq fun _ => rfl
  exact Primrec.fin_curry₁.2 h

theorem placeT_primrec :
    Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => placeT x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hc : Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      (Tile.Construction.Model.Scale.scaleR5 x.1.1 : ℤ)) :=
    natCast_primrec.comp (Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      (Primrec.fst.comp Primrec.fst))
  have hh : Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      Tile.Construction.Model.Repr.halfScale x.1.1) :=
    (natCast_primrec.comp
        (Primrec.nat_div.comp (Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      (Primrec.fst.comp Primrec.fst)) (Primrec.const 2))).of_eq fun _ => rfl
  unfold placeT
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst))) (add_primrec.comp hh (Primrec.fst.comp Primrec.snd))
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (add_primrec.comp hh (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.const 0))
      (add_primrec.comp hh (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem idLookup_primrec : Primrec₂ idLookup := by
  unfold idLookup
  exact ((Primrec.list_getD 0).comp
    ((Primrec.dom_finite fun k : Fin 4 => allEntries.map (idFun k)).comp Primrec.fst)
    ((Primrec.list_idxOf₁ allEntries).comp Primrec.snd)).to₂

attribute [local irreducible] placeT rhoT

theorem placementL_primrec :
    Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      placementL x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hr : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      rhoT x.2.2.1 x.2.1) :=
    rhoT_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      (x.1, rhoT x.2.2.1 x.2.1)) :=
    Primrec.pair Primrec.fst hr
  have hp := placeT_primrec.comp hq
  have hl := Primrec.list_cons.comp (Primrec.fst.comp hp) (Primrec.list_cons.comp
    (Primrec.fst.comp (Primrec.snd.comp hp)) (Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.snd.comp hp)) (Primrec.const ([] : List ℤ))))
  have hid : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      idLookup x.2.2.1 x.2.2.2) :=
    idLookup_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcode := (Primrec.of_equiv_symm (e := SeedPlacementCode.equivData)).comp
    (Primrec.pair hl hid)
  exact hcode.of_eq fun _ => rfl

theorem headCoords_primrec : Primrec headCoords := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have hcoords : Primrec PositionCode.coords := by
    have h : Primrec PositionCode.equivList := by
      rw [← Primrec.encode_iff]
      exact Primrec.encode
    exact h
  refine (hcoords.comp (Primrec.fst.comp (Primrec.option_getD.comp
    (Primrec.list_head?.comp hseed) (Primrec.const ((⟨[]⟩ : PositionCode), 0))))).of_eq
    fun code => ?_
  unfold headCoords
  cases code.seed <;> rfl

attribute [local irreducible] maskRaw wordsRaw keyedRel placementL headCoords

theorem maskFun_primrec : Primrec (fun code : CanonicalTargetCode 2 => maskRaw code) :=
  Primrec.fin_curry.2 maskRaw_primrec

theorem wordsFun_primrec : Primrec (fun code : CanonicalTargetCode 2 => wordsRaw code) :=
  Primrec.fin_curry.2 wordsRaw_primrec

theorem keyedCode_primrec : Primrec (fun code : CanonicalTargetCode 2 =>
    keyedRel code.tiles.length (maskRaw code) (wordsRaw code)) := by
  have h :=
      keyedRel_primrec.comp
      (Primrec.pair Tile.Construction.Platform.ExecutableScale.tilesLength_primrec
    (Primrec.pair maskFun_primrec wordsFun_primrec))
  exact h.of_eq fun _ => rfl

theorem originCode_primrec : Primrec (fun code : CanonicalTargetCode 2 =>
    (code.tiles.length, (headCoords code).getD 0 0, (headCoords code).getD 1 0)) :=
  Primrec.pair Tile.Construction.Platform.ExecutableScale.tilesLength_primrec (Primrec.pair
    ((Primrec.list_getD 0).comp headCoords_primrec (Primrec.const 0))
    ((Primrec.list_getD 0).comp headCoords_primrec (Primrec.const 1)))

theorem placementCode_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      placementL x.1.tiles.length ((headCoords x.1).getD 0 0) ((headCoords x.1).getD 1 0)
        x.2) := by
  have h := placementL_primrec.comp
    (Primrec.pair (originCode_primrec.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun _ => rfl

/-- **The native seed list is primitive recursive in the code.** -/
theorem nativeSeedRaw_primrec : Primrec nativeSeedRaw := by
  have h := Primrec.list_map keyedCode_primrec placementCode_primrec.to₂
  refine h.of_eq fun code => ?_
  unfold nativeSeedRaw
  rfl

end Tile.Construction.Native.SeedPrimrec



end

-- source: Tile.Construction.Native.ProgramSerialization
section

set_option autoImplicit false

namespace Tile.Construction.Native.ProgramSerialization

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Construction.Native.ExecutableDecoder (row decodeRank commitB centreAt sideAt centreIdx seedId index)

open Tile.Simulation.BoundedLengthSearch (firstBelow)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem decoderRows_primrec : Primrec decoderRows := by
  have hlen : Primrec (fun code : CanonicalTargetCode 2 =>
      (Tile.Construction.Platform.Platform.tileIndex.tileCount + 1) ^
        (Tile.Construction.Model.Scale.scaleR5 code.tiles.length ^ 3)) :=
    PlatformTileIndex.nat_pow_primrec.comp (Primrec.const _)
      (PlatformTileIndex.nat_pow_primrec.comp
        (Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
          Tile.Construction.Platform.ExecutableScale.tilesLength_primrec) (Primrec.const 3))
  exact Primrec.list_map (Primrec.list_range.comp hlen)
      Tile.Construction.Native.ExecutableDecoder.row_primrec

end

end Tile.Construction.Native.ProgramSerialization



end

-- source: Tile.Construction.Native.ExecutableCompiler
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope

open Tile.Construction.Native.ProgramSerialization (decoderRows decoderRows_primrec)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SeedPrimrec (nativeSeedRaw_primrec)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem sideOf_primrec : Primrec sideOf :=
  Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      Tile.Construction.Platform.ExecutableScale.tilesLength_primrec

theorem rowR_primrec : Primrec (fun x : CanonicalTargetCode 2 × ℕ => rowR x.1 x.2) :=
  Tile.Construction.Native.ExecutableDecoder.row_primrec.comp (rootCode_primrec.comp Primrec.fst)
      Primrec.snd

theorem envR_primrec : Primrec envR :=
  envC_primrec.comp (Primrec.pair sideOf_primrec codeSeed_primrec)

theorem acceptR_primrec : Primrec₂ acceptR :=
  accept_primrec Tile.Construction.Platform.Platform.tileIndex sideOf_primrec rowR_primrec

theorem compileSeed_primrec : Primrec compileSeed :=
  grow_primrec Tile.Construction.Platform.Platform.tileIndex
      (nativeSeedRaw_primrec.comp rootCode_primrec)
    envR_primrec acceptR_primrec (Primrec.list_length.comp envR_primrec)

theorem compile_primrec_proof : Primrec compile := by
  have h : Primrec (fun p : ℕ × List SeedPlacementCode × List (Option ℕ) =>
      (⟨p.1, p.2.1, p.2.2⟩ : ProgramData)) :=
    Primrec.of_equiv_symm (e := ProgramData.equivData)
  exact (h.comp (Primrec.pair Tile.Construction.Platform.ExecutableScale.scalePred_primrec
    (Primrec.pair compileSeed_primrec (decoderRows_primrec.comp rootCode_primrec)))).of_eq
      fun _ => rfl

end

end Tile.Construction.Native.ExecutableCompiler



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.ExecutableCompiler in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Simulation.CanonicalSingletonRoot in
open Tile.Simulation.SeedListReplay in
open Tile.Simulation.SeedListSearch in
open Tile.Simulation.BlockEnvelope in
open Tile.Construction.Native.ProgramSerialization (decoderRows) in
open Tile.Construction.Native.SeedRaw (nativeSeedRaw) in
open Tile.Construction.Native.SingletonCompiler (compileSingleton) in
theorem solution :
    Primrec compile :=
  @Tile.Construction.Native.ExecutableCompiler.compile_primrec_proof
end
