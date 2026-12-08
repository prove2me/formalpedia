-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozen_signed_packet_geometry
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T22:12:36.671098+00:00
-- url     : https://prove2.me/submissions/f2d0c703-3607-4fe3-bf9e-069397037553

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Theorems.hex_ec.hex_89.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_EnrichedOuter_Machine_terminalPrivatePrograms_bankCap
import Theorems.hex_72.hex_77.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_SeedPlan_frozen_profile_pins
import Theorems.hex_84.hex_d4.Thm_OAI_Computability_BorderVNP_Packing_SewnField_Grid_staged_terminal_joint_image
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

/-- All wires meeting one source block fit in its `g` bit slots. -/
theorem pieceWidth_le (hg : 0 < g) (c : Pieces start g link) : pieceWidth start g c ≤ g := by
  let off (j : Fin (pieceWidth start g c)) : Fin g :=
    ⟨(start c.1 false + (pieceOffset start g c j).val) % g, Nat.mod_lt _ hg⟩
  have hinj : Function.Injective off := by
    intro i j h
    have hi := congrArg Prod.fst (pieceOffset_blocks start g c i)
    have hj := congrArg Prod.fst (pieceOffset_blocks start g c j)
    have hdiv := hi.trans hj.symm
    change (start c.1 false + (pieceOffset start g c i).val)/g =
      (start c.1 false + (pieceOffset start g c j).val)/g at hdiv
    have hmod := congrArg Fin.val h
    dsimp [off] at hmod
    have h₁ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c i).val) g
    have h₂ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c j).val) g
    rw [hdiv,hmod] at h₁
    exact (pieceOffset_strictMono start g c).injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective off hinj

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

private theorem ordinal_inj : Function.Injective (fieldOrdinal (r := r) (R := R)) := by
  intro v w h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [fieldOrdinal,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm] using h

private theorem proc_le {v w : Fin r × Fin R} (h : fieldOrdinal v ≤ fieldOrdinal w) : v.1.val ≤ w.1.val := by
  by_contra! hz
  have hx := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hx
  have := w.2.isLt
  dsimp [fieldOrdinal] at h
  omega

private theorem gap (fits : R*link ≤ stride) (a b : Bool × F) (k : ℕ)
    (h : fieldOrdinal (ends a).2 + k ≤ fieldOrdinal (ends b).2) :
    endStart ends literal stride link a.2 a.1 + k*link ≤ endStart ends literal stride link b.2 b.1 := by
  have hz (x : Bool × F) : endStart ends literal stride link x.2 x.1 =
      fieldOrdinal (ends x).2 * link + (ends x).2.1.val*(stride-R*link) + literal := by
    rcases x with ⟨s,f⟩
    unfold endStart fieldOrdinal
    rw [show stride = (stride-R*link)+R*link from (Nat.sub_add_cancel fits).symm] at ⊢
    rw [Nat.add_sub_cancel]
    ring
  have hl := Nat.mul_le_mul_right link h
  have hp := Nat.mul_le_mul_right (stride-R*link) (proc_le (show fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 by omega))
  rw [Nat.add_mul] at hl
  rw [hz a,hz b]
  omega

private theorem same_block_lt {x y b : ℕ} (hb : 0 < b) (he : x/b = y/b) : x < y+b := by
  have hx := Nat.div_add_mod' x b
  have hy := Nat.div_add_mod' y b
  have hm := Nat.mod_lt x hb
  rw [he] at hx
  omega

private theorem sample_block (c : Pieces (endStart ends literal stride link) g link) (s : Bool) :
    (endStart ends literal stride link c.1 s + (sample ends literal stride link g c).val)/g =
      (endBlock ends literal stride link g c s).2 := by
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {ends literal stride link g}

/-- One fixed-width block meets at most two successive fields in the actual
processor-major order, including the gap for literal and additional pin fields. -/
theorem field_ordinal_le_succ {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (he : (endStart ends literal stride link a.2 a.1 + i.val)/g =
      (endStart ends literal stride link b.2 b.1 + j.val)/g) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2+1 := by
  by_contra! h
  have hh := gap ends literal stride link fits b a 2 (by omega)
  have hc := same_block_lt hg he
  have hj := j.isLt
  omega

/-- The public descriptors for positive exterior cables at one site of one
team number at most four. Empty intervals receive no descriptors. -/
theorem ends_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : T) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (endStart ends literal stride link) g link =>
      endBlock ends literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let code (x : A) : Fin 2 × Fin 2 :=
    (⟨fieldOrdinal (ends (x.val.1,x.val.2.1)).2 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(endBlock ends literal stride link g x.val.2 (!x.val.1)).2 % 2, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective code := by
    rintro ⟨⟨a,c⟩,ha⟩ ⟨⟨b,d⟩,hb⟩ he
    have hx := congrArg (fun y : Fin 2 × Fin 2 => y.1.val) he
    have hy := congrArg (fun y : Fin 2 × Fin 2 => y.2.val) he
    dsimp only [code] at hx hy
    let i := sample ends literal stride link g c
    let j := sample ends literal stride link g d
    have site : (L c.1 a + i.val)/g = (L d.1 b + j.val)/g :=
      (sample_block _ _ _ _ _ c a).trans ((congrArg Prod.snd (ha.trans hb.symm)).trans
        (sample_block _ _ _ _ _ d b).symm)
    have h₁ := field_ordinal_le_succ (a := (a,c.1)) (b := (b,d.1)) fits hg small site
    have h₂ := field_ordinal_le_succ (a := (b,d.1)) (b := (a,c.1)) fits hg small site.symm
    have hv : fieldOrdinal (ends (a,c.1)).2 = fieldOrdinal (ends (b,d.1)).2 := by omega
    have hteam := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,c.1)).1 = (ends (b,d.1)).1 at hteam
    have hfield := ends.injective (Prod.ext hteam (ordinal_inj hv))
    rcases c with ⟨f,c,hc⟩
    rcases d with ⟨z,d,hd⟩
    change (a,f) = (b,z) at hfield
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have ij := same_block_lt hg site
    have ji := same_block_lt hg site.symm
    change L f a + i.val < L f a + j.val + g at ij
    change L f a + j.val < L f a + i.val + g at ji
    have nr (v w : Fin link) (h : v.val < w.val+g) :
        (L f (!a)+v.val)/g ≤ (L f (!a)+w.val)/g + 1 := by
      rw [← Nat.add_div_right _ hg]
      exact Nat.div_le_div_right (by omega)
    have rem₁ := nr i j (by omega)
    have rem₂ := nr j i (by omega)
    have hi := sample_block ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)
    have hj := sample_block ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)
    change (L f (!a)+i.val)/g = _ at hi
    change (L f (!a)+j.val)/g = _ at hj
    rw [hi,hj] at rem₁ rem₂
    have hremote : (endBlock ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)).2 =
      (endBlock ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)).2 := by omega
    have hlocal := congrArg Prod.snd (ha.trans hb.symm)
    have hcd : c = d := by
      cases a
      · exact Prod.ext hlocal hremote
      · exact Prod.ext hremote hlocal
    subst d
    rfl
  simpa [A,Fintype.card_subtype] using Fintype.card_le_of_injective code inj

private theorem ordinal_le_of_raw {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride)
    (he : endStart ends literal stride link a.2 a.1 + i.val =
      endStart ends literal stride link b.2 b.1 + j.val) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 := by
  by_contra! h
  have hz := gap ends literal stride link fits b a 1 (by omega)
  have := j.isLt
  omega

/-- All bits in the incident exterior intervals at one team and block together
fit in its actual `g` raw slots. Distinct intervals cannot claim the same bit. -/
theorem width_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (u : T) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (endStart ends literal stride link) g link //
      endBlock ends literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let Bits := Σ x : A, Fin (pieceWidth L g x.val.2)
  let pos (x : Bits) := L x.1.val.2.1 x.1.val.1 + (pieceOffset L g x.1.val.2 x.2).val
  let loc (x : Bits) : Fin g := ⟨pos x % g,Nat.mod_lt _ hg⟩
  have addr (x : Bits) : pos x / g = s := by
    have h := pieceOffset_blocks L g x.1.val.2 x.2
    have he := congrArg Prod.snd x.1.property
    rcases x with ⟨⟨⟨a,c⟩,ha⟩,i⟩
    cases a
    · exact (congrArg Prod.fst h).trans he
    · exact (congrArg Prod.snd h).trans he
  have hi : Function.Injective loc := by
    intro x y h
    have hx := Nat.div_add_mod' (pos x) g
    have hy := Nat.div_add_mod' (pos y) g
    have hm := congrArg Fin.val h
    change pos x % g = pos y % g at hm
    rw [addr x,hm] at hx
    rw [addr y] at hy
    have he := hx.symm.trans hy
    rcases x with ⟨⟨⟨a,⟨f,⟨c,hc⟩⟩⟩,ha⟩,i⟩
    rcases y with ⟨⟨⟨b,⟨z,⟨d,hd⟩⟩⟩,hb⟩,j⟩
    let ci : Pieces L g link := ⟨f,⟨c,hc⟩⟩
    let cj : Pieces L g link := ⟨z,⟨d,hd⟩⟩
    change L f a + (pieceOffset L g ci i).val = L z b + (pieceOffset L g cj j).val at he
    have hv := Nat.le_antisymm (ordinal_le_of_raw (a := (a,f)) (b := (b,z)) fits he)
      (ordinal_le_of_raw (a := (b,z)) (b := (a,f)) fits he.symm)
    have ht := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,f)).1 = (ends (b,z)).1 at ht
    have hfield := ends.injective (Prod.ext ht (ordinal_inj hv))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have hoff := Fin.ext (Nat.add_left_cancel he)
    have hcd := (pieceOffset_blocks L g ci i).symm.trans
      ((congrArg (blockPair L g f) hoff).trans (pieceOffset_blocks L g cj j))
    change c = d at hcd
    subst d
    have hij := (pieceOffset_strictMono L g ci).injective hoff
    subst j
    rfl
  simpa [Bits,A,Fintype.card_sigma] using Fintype.card_le_of_injective loc hi

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- A raw slot whose intra-processor position lies at or after the literal
belongs to the link-sized field decoded by division. -/
theorem mem_decoded {literal stride link x : ℕ} (positive : 0 < link) (h : literal ≤ x%stride) :
    let A := (x/stride)*stride + literal + ((x%stride-literal)/link)*link
    A ≤ x ∧ x < A+link := by
  have hp := Nat.div_add_mod' x stride
  have hk := Nat.div_add_mod' (x%stride-literal) link
  have hm := Nat.mod_lt (x%stride-literal) positive
  omega

/-- The live interval test can be performed on an arbitrary candidate before
constructing its proof of occupancy. -/
theorem mem_bounds_iff {A B g link s t i : ℕ} (hg : 0 < g) (hi : i < link) :
    (bounds A B g link s t).1 ≤ i ∧ i < (bounds A B g link s t).2 ↔
      (A+i)/g = s ∧ (B+i)/g = t := by
  simp only [bounds,max_le_iff,lt_min_iff,Nat.div_eq_iff hg]
  omega

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- The first branch digit strides by the full number of copies beneath that branch. -/
theorem copyIndex_val (k b : ℕ) (i : Fin k) (j : Fin (k^b)) :
    (copyIndex k b (i,j)).val = k^b * i.val + j.val := Nat.add_comm _ _

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalOriginalRowTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- A leaf address is computed by placing its child rectangle at the public
offset and then applying the same lookup to the remaining digits. -/
theorem flatOffset_succ (offset : ℕ → Fin k → ℕ) (n : ℕ) (j : Fin k) (u : Fin (k^n)) :
    flatOffset offset (n+1) (copyIndex k n (j,u)) = offset n j + flatOffset offset n u := by
  simp only [flatOffset,Equiv.symm_apply_apply]

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

include next in
/-- A row read directly from each complete state follows the fixed child
offsets down its attained history. The original leaves may have different
physical layouts and assigned row numbers. -/
theorem assignedRows (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    read n (state S n hn (leavesEquiv k _ n flat) q) p =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    obtain ⟨j,p⟩ := p
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun u => flat (copyIndex k n (j,u))
    let c := fun j => state S n hl.le (leavesEquiv k _ n (child j)) (q.1 j)
    have hs := next n hl c q.2 j p
    have hc := ih hl.le (child j) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

include next in
/-- The final row in the physical history on the specified flat leaves,
read using the public copy number and original port. -/
theorem assignedRows_flat (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (z : Fin (k^n) × P) :
    read n (state S n hn (leavesEquiv k _ n flat) q) ((portEquiv k P n).symm z) =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 :=
  (assignedRows S offset read next n hn flat q ((portEquiv k P n).symm z)).trans
    (congrArg (fun y : Fin (k^n) × P => flatOffset offset n y.1 + read 0 (flat y.1) y.2)
      ((portEquiv k P n).apply_symm_apply z))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- Exact public or expanded cost at the selected sites after sewing. -/
theorem Bundle.localRecords_layout [Fintype Free] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        B.endRecords expanded test := by
  let w := fun c => recordCost expanded (width c)
  have endSum : ∀ s : Bool, testedWidth (fun e => recordCost expanded (B.layout.width e))
      (fun e => test ((if s then B.layout.dst else B.layout.src) e)) =
      testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test ((if s then N.dst else N.src) e)) +
      testedWidth w (fun c => test (B.endpoint c s)) := by
    intro s
    cases s <;> unfold testedWidth <;>
      change (∑ e : N.Edge ⊕ Cable, _) = _ <;>
      rw [Fintype.sum_sum_type] <;> rfl
  have hw : B.endRecords expanded test =
      testedWidth w (fun c => test (B.endpoint c true)) + testedWidth w (fun c => test (B.endpoint c false)) := by
    unfold Bundle.endRecords testedWidth
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold localRecords boxCableRecords
  have hs := endSum false
  have hd := endSum true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hs hd
  rw [hs,hd,hw]
  change testedWidth _ test + (_ + _) + (_ + _) + testedWidth (fun _ : Free => recordCost expanded 1) _ =
    testedWidth _ test + _ + _ + testedWidth (fun _ : Free => recordCost expanded 1) _ + (_ + _)
  ac_rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPhysicalVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFourSlotLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open Finset

variable {R r literal stride link g V : ℕ}

/-- Every positive row decoded at a padded four-slot address is the genuine
ordered interval between its two actual team blocks, and encodes back to
the same address. -/
theorem exists_index_of_live (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (team : Fin (R+1)) (site : Fin V) (right next : Bool)
    (live : (row R r literal stride link g team.val site.val right next).live = true) :
    ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link,
      index V hg fit room c = (team,site,right,next) := by
  let base := site.val*g
  let x := base + if right then g-1 else 0
  let p := x/stride
  let col := x%stride
  let k := (col-literal)/link
  let A := p*stride+literal+k*link
  let B := p*stride+literal+team.val*link
  let firstRemote := (B+(base-A))/g
  let m := firstRemote+next.toNat
  let cut := bounds A B g link site.val m
  change decide (p<r ∧ literal≤col ∧ k<R ∧ team.val≤k ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2) = true at live
  obtain ⟨hp,hl,hk,ht,hdup,hcut⟩ := of_decide_eq_true live
  let high : Fin (R+1) := ⟨k+1,by omega⟩
  let b : Routing.Block (R+1) := ⟨(team,high),show team.val < k+1 by omega⟩
  let f : Routing.Block (R+1) × Fin r := (b,⟨p,hp⟩)
  have loRank : (fieldRank b false).val = k := by
    change (if high.val < team.val then high.val else high.val-1) = k
    dsimp [high]
    rw [ite_eq_right (by omega)]
  have hiRank : (fieldRank b true).val = team.val := by
    change (if team.val < high.val then team.val else team.val-1) = team.val
    rw [ite_eq_left (show team.val < high.val from b.property)]
  let st := fieldStart (R := R) (r := r) literal stride link
  have hA : st f false = A := by
    change p*stride+literal+(fieldRank b false).val*link = _
    rw [loRank]
  have hB : st f true = B := by
    change p*stride+literal+(fieldRank b true).val*link = _
    rw [hiRank]
  have bitLt : cut.1 < link := hcut.trans_le (Nat.min_le_left _ _)
  let bit : Fin link := ⟨cut.1,bitLt⟩
  have hpair : blockPair st g f bit = (site.val,m) := by
    have h := (mem_bounds_iff (A := A) (B := B) (s := site.val) (t := m) hg bitLt).mp ⟨le_rfl,hcut⟩
    simpa only [blockPair,hA,hB,bit] using Prod.ext h.1 h.2
  let c : Pieces st g link := ⟨f,⟨(site.val,m),mem_image.mpr ⟨bit,mem_univ _,hpair⟩⟩⟩
  have hraw : A ≤ x ∧ x < A+link := mem_decoded (hg.trans_le small) hl
  have hright : rightProbe c = right := by
    change decide (¬(st f false ≤ base ∧ base < st f false+link)) = right
    rw [hA]
    cases right
    · have hx : x = base := by simp [x]
      rw [hx] at hraw
      simp [hraw]
    · have hn : ¬(A≤base ∧ base<A+link) := hdup.resolve_left (by decide)
      simp [hn]
  have hbase : remoteBase c = firstRemote := by
    change (st f true+(site.val*g-st f false))/g = _
    rw [hA,hB]
  have hnext : nextBlock c = next := by
    change decide (m ≠ remoteBase c) = next
    rw [hbase]
    cases next <;> simp [m]
  refine ⟨c,?_⟩
  change (team,site,rightProbe c,nextBlock c) = _
  rw [hright,hnext]

/-- The four-slot reader's live flag recognizes exactly the image of the injective
address map of occupied intervals. -/
theorem row_live_iff (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (x : Fin (R+1) × Fin V × (Bool × Bool)) :
    (row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2).live = true ↔
      ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, index V hg fit room c = x := by
  constructor
  · exact exists_index_of_live hg small fit room x.1 x.2.1 x.2.2.1 x.2.2.2
  · rintro ⟨c,rfl⟩
    exact congrArg Row.live (row_index c hg small fit)

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalCellOrdinals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

include ready in
/-- Site ownership is the public ordinal of the original terminal integral route
reduced modulo its actual final cover level. -/
theorem owner_value (v : N.layout.Site) :
    value (fun j => (frame enum number fit (allowedMoves I L)).eval x (rows.site v,j)) =
      (number (reduceMove d (r.origin v))).val := by
  let tile : Fin q → Deck (d+1) := fun i => r.origin v (enum i)
  have key : wordValue x (query (rows.site v)) = (productKey q (d+1) tile).val := by
    change value (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) = _
    have encoded : (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) =
        keyWord q (d+1) tile := funext fun j => ready.origins v _
    rw [encoded]
    rfl
  have chosen := PackedLookup.lookup_value (layout (Fin q → Deck (d+1)) (Fin S.sites))
    (productKey q (d+1)) (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query x
    (rows.site v) tile key
  have canonical : tile ∘ enum.symm = reduceMove d (r.origin v) := by
    funext i
    simp [tile,reduceMove]
  simpa only [frame,fixed_value,canonical,Fin.val_castLE] using chosen

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Recover a constant word from its public pins. -/
theorem constPins_value {σ : Type*} [Fintype σ] (x : σ → Bool) (w a : ℕ) (fit : a < 2^w) :
    value ((constants σ).eval x ∘ constPins w a) = a := by
  rw [constants_eval]
  exact (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicNodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C301 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C301 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedExtent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (OAI.Computability.BorderVNP.Packing.Inherited.Views.virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

/-- Relabelling the external ports at an epoch boundary keeps the exact stored
site and cable rows. Each flattened port is still attached to its original site. -/
theorem Ready.flatten {I P : Type} [Fintype I] {K : Type*} {q d D k b w : ℕ} {L : ℝ}
    {enum : Fin q ≃ I} {bits : P → ℕ} {p : Pack D (Port k P b) (width bits k b) K}
    {r : SiteRoutes p I d L} {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site}
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (h : Ready enum p r rows dummy x) :
    Ready enum (flattenPack b p) r.flatten rows.flatten dummy x :=
  ⟨⟨h.names.addresses,h.names.widths⟩,h.origins,h.present,h.active,h.hole,h.move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- The three exterior fields at the true wire's stable sparse ordinal are
its low and high host names and its complete field interval width. -/
theorem Params.ordinal_fields (p : Params) (h : p.Valid) (name : ℕ → ℕ → ℕ) (c : p.Wires) :
    let i := p.ordinal h c
    p.pointer name i false = name c.1.1.val.1.val c.2.val.1 ∧
      p.pointer name i true = name c.1.1.val.2.val c.2.val.2 ∧ p.width i = cableWidth c := by
  have fit : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link := by omega
  have key : p.key (p.ordinal h c) = FourSlot.index p.sites h.block fit h.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  simp only [Params.pointer,Params.width,Params.record,key,FourSlot.index,
    FourSlot.row_index c h.block h.small fit,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial⟩

/-- A reserved ordinal outside the physical wire image has zero width in the
actual Boolean columns, independently of its natural clipped arithmetic. -/
theorem Params.width_unused (p : Params) (h : p.Valid) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal h)) : p.width j = 0 := by
  have live : (p.record j).live ≠ true := by
    intro isLive
    obtain ⟨c,he⟩ := (FourSlot.row_live_iff h.block h.small (by omega) h.room (p.key j)).mp isLive
    apply unused
    refine ⟨c,?_⟩
    apply (FourSlot.slotOrdinal _ _).symm.injective
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  simp [Params.width,live]

/-- Every old or new slot not hit by the combined embedding is a hole on its own side. -/
theorem merged_hole {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old)
    (i : Fin (old+p.slots)) (hi : i ∉ Set.range (mergedEdges p h prev)) :
    match finSumFinEquiv.symm i with
    | .inl j => j ∉ Set.range prev
    | .inr j => j ∉ Set.range (p.ordinal h) := by
  rcases eq : finSumFinEquiv.symm i with j|j
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inl e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inr e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- A previously verified placement supplies all the surviving sparse columns. -/
theorem CoreColumns.of_represents {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n} {σ : Type*} {F : Fields s m n C d k w σ}
    {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x) :
    CoreColumns N cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

private theorem input_value {σ : Type*} [Fintype σ] (x : σ → Bool) {b : ℕ} (pins : Fin b → σ) :
    value ((constants σ).eval x ∘ (fun j => .inl (pins j))) = value (x ∘ pins) := by
  rw [constants_eval]; rfl

/-- Exact sparse field representation of the sewn terminal pack. Old branch-dependent
columns are read from the incoming frame. The exterior row names depend only on the
retained original block hosts; the same site and edge ordinal maps can feed the prefix
scan, the cable triples and the cell evaluator. -/
theorem sewn_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {P : Type} {N : Network D P (fun _ => 1)} {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts N phys p.g) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin old)
    {σ : Type*} [Fintype σ] (F : Fields s old n C d k w σ) (x : σ → Bool)
    (core : CoreColumns N cell aux siteID edgeID F x) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Packing.CellAddressPhysical.Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((constants σ).eval x) := by
  have bound (c : p.Wires) (side : Bool) :=
    fieldBlock_lt p.literal (2*p.literal+p.R*p.link) p.link p.g p.sites hp.block
      (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c side
  have keyLow (c : p.Wires) : name c.1.1.val.1.val c.2.val.1 =
      (F.sites (siteID (h.bundle.endpoint c false))).val :=
    host c.1.1.val.1 c.2.val.1 (bound c false)
  have keyHigh (c : p.Wires) : name c.1.1.val.2.val c.2.val.2 =
      (F.sites (siteID (h.bundle.endpoint c true))).val :=
    host c.1.1.val.2 c.2.val.2 (bound c true)
  constructor
  · intro v; exact (input_value x _).trans (core.owner v)
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.src e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.src e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c false))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).1,keyLow]
      exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.dst e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.dst e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c true))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.1,keyHigh]
      exact constPins_value x d _ (F.sites _).isLt
  · intro a
    change value ((constants σ).eval x ∘ (fields F p name).ptr (.inr (finProdFinEquiv a))) =
      (F.sites (siteID (h.groupOwner a))).val
    simp only [fields,Equiv.symm_apply_apply,host a.1 a.2.val a.2.isLt]
    exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inl (edgeID e)))) = N.width e
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.edge e)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inr (p.ordinal hp c)))) = cableWidth c
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.2]
      exact constPins_value x w _ ((pieceWidth_le _ _ hp.block c).trans_lt word)
  · intro v; exact (input_value x _).trans (core.stage v)
  · intro _; exact constPins_value x _ _ word
  · intro i hole
    have inactive := merged_hole p hp edgeID i hole
    rcases key : (finSumFinEquiv.symm i : Fin old ⊕ Fin p.slots) with j|j
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inl,input_value]
      exact core.edgeHole j inactive
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inr,p.width_unused hp j inactive]
      exact constPins_value x _ _ (Nat.two_pow_pos _)
  · intro i hole; exact (input_value x _).trans (core.stageHole i hole)
  · intro i hole; exact (hole ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Exposing fine lanes for the contraction retains every *internal* sparse field.
No fine-lane directory is created or read. -/
theorem CoreColumns.fine {D s old n C d k w : ℕ} {A P : Type} {width : A → ℕ}
    {L : Network D A width} (lane : P ↪ Σ a, Fin (width a)) {cell : L.Site → Fin C} {aux : L.Site → ℕ}
    {siteID : L.Site ↪ Fin s} {edgeID : L.Edge ↪ Fin old} {σ : Type*} {F : Fields s old n C d k w σ}
    {x : σ → Bool} (h : CoreColumns L cell aux siteID edgeID F x) :
    CoreColumns (FineView.layout L lane) cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- From the original compressed pack's already checked sparse field representation,
the composite public Boolean frame represents the actual physically sewn and
grouped network, with the exact same internal gate sharing and physical slot order. -/
theorem frame_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {A P : Type} {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L lane) phys p.g) (cell : L.Site → Fin C) (aux : L.Site → ℕ)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin old) (portID : A ↪ Fin n)
    {σ γ : Type*} [Fintype σ] [Fintype γ] (F : Fields s old n C d k w σ) (source : Frame γ σ) (y : γ → Bool)
    (checked : Represents L cell aux siteID edgeID portID F (source.eval y)) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((withSewnFields source).eval y) := by
  have vals : (withSewnFields source).eval y = (constants σ).eval (source.eval y) :=
    funext fun i => Frame.subst_eval _ _ y i
  rw [vals]
  exact sewn_represents p hp h cell aux siteID edgeID F _ ((CoreColumns.of_represents checked).fine lane)
    name host word

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalGroupedHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- All exported block pointers name exactly the physical attachment, including
tiles with no live processor lane. -/
theorem attached_name {s : ℕ} (site : L.Site ↪ Fin s) (offset : Fin groups → ℕ)
    (origin : ∀ z : Fin groups × Fin tiles, (site (L.attach z)).val = offset z.1+z.2.val)
    (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
    attachedName offset copies u.val i = (site ((attachedHosts G pos count L).host (u,i))).val := by
  let group := (teamBlocks groups copies count u).1
  have fit : u.val/copies < groups := group.isLt
  rw [attachedName,dite_eq_left fit]
  change _ = (site (L.attach (group,if h : i<tiles then ⟨i,h⟩ else ⟨0,pos⟩))).val
  rw [dite_eq_left hi]
  exact (origin (group,⟨i,hi⟩)).symm

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewGroupedBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingWideFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport

variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- The integer on the extended pins equals the original integer. -/
theorem widthPins_value (h : w≤b) (zero : σ) (a : Fin w → σ) (x : σ → Bool) (hz : x zero=false) :
    value (x ∘ widthPins h zero a) = value (x ∘ a) := by
  have atWidth (v : ℕ) (eq : b=w+v) :
      value (x ∘ fun j : Fin b => OAI.Computability.BorderVNP.Packing.extend zero a v (Fin.cast eq j)) = value (x ∘ a) := by
    subst b
    change value (x ∘ OAI.Computability.BorderVNP.Packing.extend zero a v) = _
    rw [OAI.Computability.BorderVNP.Packing.extend_map,hz,OAI.Computability.BorderVNP.Packing.extend_value]
  exact atWidth (b-w) (by omega)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

omit [Fintype σ] in
/-- The same true network, staging sizes and sparse holes are represented
at the chosen external geometry width, including every unused pointer row. -/
theorem widened_represents (h : w≤b) (zero : σ) (x : σ → Bool) (hz : x zero=false)
    (rep : Represents N cell aux site edge port F x) :
    Represents N cell aux site edge port (F.widenWidths h zero) x := by
  refine ⟨rep.owner,rep.src,rep.dst,rep.attach,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Fields.widenWidths,widthPins_value h zero _ x hz]
  exacts [rep.edge,rep.stage,rep.port,rep.edgeHole,rep.stageHole,rep.portHole]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

theorem groupRow_pair {groups tiles : ℕ} (offset : Fin groups → ℕ) (z : Fin groups × Fin tiles) :
    groupRow offset (finProdFinEquiv z) = offset z.1+z.2.val := by simp [groupRow]

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- The named old cable pointers, widths, holes, and dynamic final cell are obtained
from the returned route table; the auxiliary frame runs on the same assignment. -/
theorem route_represents {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site) (portID : P ↪ Fin n)
    (vf : S.sites ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ)
    (portAddr : ∀ p, portHost (portID p) = (rows.site (N.layout.attach p)).val)
    (portWidth : ∀ p, portBits (portID p) = bits p) (portRoom : ∀ p, portBits p < 2^w)
    (portHole : ∀ i ∉ Set.range portID, portBits i = 0)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w))
    (aux : Frame σ (Fin S.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (size : N.layout.Site → ℕ)
    (atSite : ∀ v, value (fun j => aux.eval x (rows.site v,j)) = size v)
    (empty : ∀ i ∉ Set.range rows.site, value (fun j => aux.eval x (i,j)) = 0) :
    Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove d (r.origin v))) size
      rows.site rows.edge portID (fields vf cf portHost portBits)
      ((boundFrame enum number cf route aux).eval x) := by
  let Y := (boundFrame enum number cf route aux).eval x
  have raw (a : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w) :
      Y (routed a) = route.eval x a := by simp [Y,boundFrame,routed,constants_eval]
  have stage (i : Fin S.sites) (j : Fin w) : Y (.inl (.inl (.inr (i,j)))) = aux.eval x (i,j) := by
    simp [Y,boundFrame,constants_eval]
  have con (a : Bool) : Y (.inr a) = a := by simp [Y,boundFrame,constants_eval]
  have owners (i : Fin S.sites) (j : Fin b) :
      Y (.inl (.inr (i,j))) = (frame enum number cf (allowedMoves I L)).eval (route.eval x) (i,j) := by
    have selected : (Frame.initial (Sum.inl : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w →
        _ ⊕ (Fin S.sites × Fin w))).eval ((parallelFrame route aux).eval x) = route.eval x := by
      funext a; simp
    simp [Y,boundFrame,constants_eval,selected]
  change Packing.CellAddressPhysical.Represents N.layout _ size rows.site rows.edge portID _ Y
  have loc (e : N.layout.Edge) (side : Bool) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inr (side,j)))))) =
        (rows.site (if side then N.layout.src e else N.layout.dst e)).val :=
    (ready.names.addresses _ _).trans (congrArg Fin.val (OAI.Computability.BorderVNP.Shortening.PublicEndpoints.storedSite_occupied ..))
  have edge (e : N.layout.Edge) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inl j))))) = N.layout.width e :=
    (ready.names.widths _).trans (Packing.Names.width_slot ..)
  constructor
  · intro v
    simpa only [fields,Function.comp_def,owners,Fin.castLEEmb_apply,Fin.val_castLE] using owner_value enum number cf N r rows dummy (route.eval x) ready v
  · intro e; simpa [fields,Function.comp_def,raw] using loc e true
  · intro e; simpa [fields,Function.comp_def,raw] using loc e false
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [portAddr,Nat.mod_eq_of_lt ((rows.site (N.layout.attach p)).isLt.trans_le vf)]
  · intro e; simpa only [fields,Function.comp_def,raw] using edge e
  · intro v; simpa only [fields,Function.comp_def,stage] using atSite v
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom (portID p)),portWidth]
  · intro i hi
    have val := (ready.names.widths i).trans (Packing.Names.unused_row N.layout rows.edge dummy i hi).2.2
    simpa only [fields,Function.comp_def,raw] using val
  · intro i hi; simpa only [fields,Function.comp_def,stage] using empty i hi
  · intro i hi
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom i),portHole i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProgramCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

private theorem returnedRows_site {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} {p : Pack D P bits K}
    {inner outer : Shape} (hshape : outer = inner) (row : Rows inner p.layout) (v : p.layout.Site) :
    ((returnedRows (p := p) hshape row).site v).val = (row.site v).val := by
  subst outer
  rfl

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

/-- The returned site number of each flat external port is the terminal state's stored
site number for the corresponding nested port. -/
theorem Returned.rows_attach (R : Returned (F := F) deep ht c flat words post dir hshape)
    (q : F.Hist R.run.flat) (z : Fin (fan S) × Port (fan S) P t) :
    ((R.rows q).site ((flattenPack S.rounds (F.terminal R.run.flat q).pack).layout.attach z)).val =
      ((dir (R.run.root q)).sites ((F.terminal R.run.flat q).pack.layout.attach
        ((portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm z))).val := by
  rw [R.rows_eq q]
  exact returnedRows_site (p := flattenPack S.rounds (F.terminal R.run.flat q).pack) hshape
    (Terminal.boundaryRows (dir (R.run.root q))).flatten _

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

private theorem attachRow_heq {D V E V' E' a b : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    {dir : Directory p V E} {dir' : Directory p' V' E'}
    (hl : a=b) (hv : V=V') (he : E=E') (hp : HEq p p') (hd : HEq dir dir') (z : P) :
    (dir.sites (p.pack.layout.attach z)).val = (dir'.sites (p'.pack.layout.attach z)).val := by
  cases hl; cases hv; cases he
  cases eq_of_heq hp
  cases eq_of_heq hd
  rfl

/-- An attached port keeps the exact public site number of its original outer child. -/
theorem Inputs.originalSiteRow {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {w : ℕ} {pre} {c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t} (input : Inputs deep ht budget V E cap w pre c)
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((input.flat i).val.names.sites ((input.flat i).val.placed.pack.layout.attach p)).val =
      ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let lev := S.start_level (offset S start t)
  have original := RouteRows.actual_initial S.radius_pos (input.flat i).val.placed (input.initialSites i)
    (c i).val.pack (routes deep ht c i) lev (input.originalPack i) (input.originalRoutes i)
  exact attachRow_heq lev input.siteWidth input.edgeWidth original (input.names i) p

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedNamedRowStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Shortening.PublicParallel
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem storedSiteName {D l V E : ℕ} {K P : Type} {bits : P → ℕ}
    (result saved : PlacedPack D P bits K (Cube D) l) (rows : Normalized.Directory result V E)
    (names : Normalized.Directory saved V E) (hs : saved = result.dense rows.cables)
    (hd : HEq names rows.dense) (v : result.pack.layout.Site) :
    let store : Storage result.pack.layout saved.pack.layout := by rw [hs]; exact Storage.dense _ rows.cables
    (names.sites (store.site v)).val = (rows.sites v).val := by
  subst saved
  cases eq_of_heq hd
  rfl

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {source : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ t, source.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, source.Node last high V E w k i}
variable (r : source.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (source.NamedGood last high V E w cap keep) i.val)
    (hist : (r.program.stage i c).Index e)

set_option maxHeartbeats 1200000 in
/-- The saved physical row of an arbitrary retained original vertex, including
private boxes with no live attached port. -/
theorem namedSuccessor_site (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := r.program.advance i c hist
    let s := (normalizedStage e (r.program.stage i c) hist).trans
      (Retains.store (namesStorage r.program r.saveNames i c hist))
    (a.val.names.sites (s.site ⟨j,v⟩)).val = j.val * V i.val + ((c j).val.names.sites v).val := by
  let step := r.program.stage i c
  let a := r.program.advance i c hist
  calc
    _ = ((r.directory i c hist).sites (.inl ⟨j,v⟩)).val :=
      storedSiteName (step.result e hist) a.val.placed (r.directory i c hist) a.val.names
        (r.stored i c hist) (r.saved_names i c hist) (.inl ⟨j,v⟩)
    _ = _ := (SourcePath.NamedRun.retained_sites source last high V E w cap keep hk r i c hist ⟨j,v⟩).trans (by
      change ((c j).val.names.sites v).val + V i.val*j.val = _
      ac_rfl)

/-- Row-major child offset of the host of each original external port on the
same histogram and the same named state saved by the actual step. -/
theorem namedSuccessor_row (j : Fin k) (p : Port k P i.val) :
    let a := r.program.advance i c hist
    (a.val.names.sites (a.val.placed.pack.layout.attach (j,p))).val =
      j.val * V i.val + ((c j).val.names.sites ((c j).val.placed.pack.layout.attach p)).val := by
  let s := (normalizedStage e (r.program.stage i c) hist).trans (Retains.store (namesStorage r.program r.saveNames i c hist))
  exact (congrArg (fun v => ((r.program.advance i c hist).val.names.sites v).val) (s.attach (j,p))).trans
    (namedSuccessor_site r i c hist j _)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedCompilationRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Adaptive Packing Shortening.PublicCapacity
open PackedHistoryCircuit PackedHistoryCircuit.Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T t : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {V E cap budget : ℕ → ℕ} {w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ j : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn j}
    (A : Boundary.Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t)

set_option maxHeartbeats 1800000 in
/-- Reading the host row from the actual post-frame directory gives the
incoming child's row plus its static offsets through the inner rectangles.
The digits and rectangle sizes are independent of the chosen histogram. -/
theorem compiledEpoch_row (q : A.program.program.Hist ((A.returned c).run.flat))
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((A.epoch.term c q).val.rows.site ((A.epoch.term c q).val.pack.layout.attach (i,p))).val =
      flatOffset (fun j (a : Fin S.fanIn) => a.val*V j) S.rounds i +
        ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let returned := A.returned c
  let F := A.program.program
  let stride := fun j (a : Fin S.fanIn) => a.val*V j
  let read (j : ℕ) (a : Boundary.Inner S start t V E cap w P bits j) (p : Port S.fanIn (Port (fan S) P t) j) :=
    (a.val.names.sites (a.val.placed.pack.layout.attach p)).val
  have advance (j : ℕ) (hj : j < S.rounds) (child : Fin S.fanIn → Boundary.Inner S start t V E cap w P bits j)
      (hist : (F.system.choose j hj child).Index) (a : Fin S.fanIn) (port : Port S.fanIn (Port (fan S) P t) j) :
      read (j+1) ((F.system.choose j hj child).term hist) (a,port) = stride j a + read j (child a) port :=
    namedSuccessor_row A.program ⟨j,hj⟩ child hist a port
  have inside := assignedRows_flat F.system stride read advance S.rounds le_rfl returned.run.flat q (i,p)
  have leaf : read 0 (returned.run.flat i) p = ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val :=
    (congrArg (fun a => read 0 (a i) p) returned.leaves).trans ((A.input c).originalSiteRow i p)
  exact (returned.rows_attach q (i,p)).trans (inside.trans (congrArg (flatOffset stride S.rounds i + ·) leaf))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieSewn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Occupied exterior probes are precisely the stable ordinals of true cables. -/
theorem exterior_present (p : Params) (hp : p.Valid) (i : Fin p.slots) :
    (p.record i).live = true ↔ i ∈ Set.range (p.ordinal hp) := by
  have row := FourSlot.row_live_iff hp.block hp.small (by omega : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link)
    hp.room (p.key i)
  constructor
  · intro active
    obtain ⟨c,he⟩ := row.mp active
    refine ⟨c,(FourSlot.slotOrdinal _ _).symm.injective ?_⟩
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  · rintro ⟨c,rfl⟩
    exact row.mpr ⟨c,((FourSlot.slotOrdinal _ _).symm_apply_apply _).symm⟩

/-- The complete live incidence flag on the actual combined sparse fields. -/
theorem sewn_present {old : ℕ} {σ γ E : Type*} [Fintype σ] [Fintype γ] (p : Params) (hp : p.Valid)
    (edgeID : E ↪ Fin old) (occupied : Fin old → σ) (source : Frame γ σ) (x : γ → Bool)
    (h : ∀ i, source.eval x (occupied i) = true ↔ i ∈ Set.range edgeID) (i : Fin (old+p.slots)) :
    (withSewnFields source).eval x (sewnPresent p occupied i) = true ↔
      i ∈ Set.range (mergedEdges p hp edgeID) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inl,h]
    constructor
    · rintro ⟨e,rfl⟩; exact ⟨.inl e,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inl e => exact ⟨e,Sum.inl.inj (finSumFinEquiv.injective he)⟩
      | inr c =>
        have falseEq : (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots) = .inl j := finSumFinEquiv.injective he
        cases falseEq
  | inr j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inr,
      id_eq,exterior_present p hp]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨.inr c,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inr c => exact ⟨c,Sum.inr.inj (finSumFinEquiv.injective he)⟩
      | inl e =>
        have falseEq : (Sum.inl (edgeID e) : Fin old ⊕ Fin p.slots) = .inr j := finSumFinEquiv.injective he
        cases falseEq

/-- Every grouped exterior port has a live row, including its zero-use fiber. -/
theorem grouped_port_present (p : Params) (j : Fin ((p.R+1)*p.sites)) :
    (true = true) ↔ j ∈ Set.range (finProdFinEquiv.toEmbedding : FreeBlock p.R p.sites ↪ _) :=
  ⟨fun _ => ⟨finProdFinEquiv.symm j,finProdFinEquiv.apply_symm_apply j⟩,fun _ => rfl⟩

/-- The original occupancy bits remain available through the true terminal allocation frame. -/
theorem route_present {D q d w C b : ℕ} {P K σ : Type*} {I : Type} {bits : P → ℕ} [Fintype σ] [Fintype I]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L) {s : Shape}
    (rows : Rows s N.layout) (dummy : Fin s.edges → N.layout.Site)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (i : Fin s.edges) :
    (TerminalCells.boundFrame enum number cf route aux).eval x (routePresent i) = true ↔ i ∈ Set.range rows.edge := by
  simpa only [TerminalCells.boundFrame,routePresent,OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.routed,Frame.subst_eval,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inl,parallelFrame_eval_inl] using ready.present i

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

/-- The original saved word at each site and the true post-sewing pointers
suffice for the extent of the adapted site program. Vacant rows stay zero. -/
theorem sewnExtent_covers (rep : Represents N cell (fun v => (state v).size) siteID edgeID portID F (source.eval x))
    (room : ∀ v, (state v).size + incoming N v < 2^w) :
    Covers siteID (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size) (sewnExtent F source) x := by
  let adapt := fun v => SewnField.stage (state v) (incoming N v) (runs v)
  have previous : Covers siteID (fun v => (adapt v).work) (oldExtent F) (source.eval x) := by
    constructor
    · intro v
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def,SewnField.stage,adapt] using rep.stage v
    · intro i hi
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def] using rep.stageHole i hi
  have read := extent_covers N F siteID edgeID portID (oldExtent F) (Views.EndpointData.of_rep N F siteID edgeID portID rep)
    adapt (fun _ => rfl) previous room (exists_extent F (oldExtent F)).choose ((exists_extent F (oldExtent F)).choose_spec.2 _)
  constructor
  · intro v; simpa only [sewnExtent,Frame.subst_eval] using read.live v
  · intro i hi; simpa only [sewnExtent,Frame.subst_eval] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)

local notation "O" => Pins S (d+1) B w

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedOriginalRowOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ} (C : SelectedSchedule.Compiled bits deep budget cap w)

local notation "Admit" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget)

set_option maxHeartbeats 1400000 in
/-- The genuine compiled machine reads the row of an original port at the
sum of its public copy displacements and the row in the selected leaf. -/
theorem compiledFlat_row (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admit 0)
    (q : (C.machine.system.histories n hn (leavesEquiv (fan S) _ n flat)).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := state C.machine.system n hn (leavesEquiv (fan S) _ n flat) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 +
        ((flat z.1).val.rows.site ((flat z.1).val.pack.layout.attach z.2)).val := by
  let read (n : ℕ) (s : Admit n) (p : Port (fan S) P n) := (s.val.rows.site (s.val.pack.layout.attach p)).val
  exact assignedRows_flat C.machine.system (compiledOffset S start) read
    (fun t ht c q i p => compiledEpoch_row (C.atLevel t ht) c q i p) n hn flat q z

/-- The physical row at a repeated bottom input, stated directly on the
actual finite system histogram used by the transcript checker. -/
theorem compiledRepeated_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) :
    ∀ q : (C.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index, ∀ z : Fin ((fan S)^n) × P,
    let root := state C.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  rw [← OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.flat_repeat bottom n]
  exact compiledFlat_row C n hn (fun _ => bottom)

/-- The same numeric row in the packHistory index used for the physical
tensor and the terminal receiving-site injection. -/
theorem compiledPack_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom C.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := (packHistory bottom C.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  let eqv := outerEquiv (T := T) bottom C.machine.epoch n hn
  have hx := compiledRepeated_row C bottom n hn
  rw [C.machine.system_eq] at hx
  have h := outerEquiv_state bottom C.machine.epoch n hn (eqv.symm q)
  change (packHistory bottom C.machine.epoch n).term (eqv (eqv.symm q)) = _ at h
  rw [eqv.apply_symm_apply] at h
  let read (s : Admit n) := (s.val.rows.site (s.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val
  exact (congrArg read h).trans (hx (eqv.symm q) z)

section Grid

variable {tiles : ℕ} {portWidth : Fin tiles → ℕ}
variable (compiled : SelectedSchedule.Compiled portWidth deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := portWidth)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget) 0)
variable (order : ∀ p : Fin tiles, (bottom.val.rows.site (bottom.val.pack.layout.attach p)).val = p.val)
include order

/-- Tile-indexed receiving row on the genuine selected pack history. -/
theorem compiledPack_gridRow (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom compiled.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := (packHistory bottom compiled.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledPack_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

end Grid
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCandidatePortNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

private theorem nestedPort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (k j : ℕ) (p : Port k P j) :
    let z := portEquiv k P j p
    (Parallel.nestedPorts k leaf j p).val = z.1.val*np+(leaf z.2).val := by
  induction j with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ j ih =>
    obtain ⟨a,p⟩ := p
    change (Parallel.nestedPorts k leaf j p).val + Parallel.nestedCapacity k np j * a.val = _
    rw [ih,WorkWords.nested_count,portEquiv_succ,copyIndex_val]
    ring

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem privatePort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (t : ℕ) (p : Port (fan S) P t) :
    let z := portEquiv (fan S) P t p
    (privatePorts S leaf t p).val = z.1.val*np+(leaf z.2).val := by
  induction t with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ t ih =>
    obtain ⟨i,p⟩ := p
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,p)
    have h := nestedPort_val (privatePorts S leaf t) S.fanIn S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,p) from Equiv.apply_symm_apply _ _] at h
    have cap : portCapacity S np t = (fan S)^t*np := by
      simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using WorkWords.path_count (np := np) S t 0
    refine h.trans ?_
    rw [ih,cap,portEquiv_succ,copyIndex_val]
    ring

/-- The numerical input ordinals of the inherited evaluator agree with
the row-major port IDs used by the native geometry exporter. -/
theorem fieldIncomingPorts_val (tiles t : ℕ) (z : Fin ((fan S)^t) × Fin tiles) :
    (fieldIncomingPorts S tiles t z).val = (finProdFinEquiv z).val := by
  have h := privatePort_val S (Function.Embedding.refl (Fin tiles)) t ((portEquiv (fan S) (Fin tiles) t).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (by change z.1.val * tiles + z.2.val = z.2.val + tiles * z.1.val; ac_rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- The staged field bus forwards both original constant inputs verbatim. -/
theorem staged_constant (x : Γ → Bool) (b : Bool) :
    (stagedSource F src).eval x (.inr b) = src.eval x (.inr b) := staged_old F src x (.inr b)

/-- The scanned extent word is the one read from the original native
branch's shared source assignment. -/
theorem staged_word (x : Γ → Bool) (i : Fin s) (j : Fin w) :
    (stagedSource F src).eval x (.inl (.inr (i,j))) = (sewnExtent F src).eval x (i,j) := by
  have eq : (Frame.initial (id : σ ⊕ Bool → _)).eval (src.eval x) = src.eval x := funext fun _ => Frame.initial_eval ..
  simp [stagedSource,sewnExtent,Frame.subst_eval,eq]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

/-- Every final slot, occupied or vacant, represents the actual adapted
private program on this sewn physical network. -/
theorem staged_represents (rep : CellAddressPhysical.Represents N cell (fun v => (state v).size) site edge port F (src.eval x))
    (room : ∀ v, (state v).size+incoming N v < 2^w) :
    CellAddressPhysical.Represents N cell (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size)
      site edge port (stagedFields F) ((stagedSource F src).eval x) := by
  have extent := sewnExtent_covers F src N site edge port cell state runs x rep room
  constructor
  all_goals simp only [stagedFields,Function.comp_def,staged_old,staged_word]
  exacts [rep.owner,rep.src,rep.dst,rep.attach,rep.edge,extent.live,rep.port,rep.edgeHole,extent.hole,rep.portHole]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Packing.Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar SelectedSchedule Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d copies : ℕ} {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring teams r time pins link inner n Edge}
variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)
local notation "axes" => Fintype.card (Cube D)

local notation "degree" => Fintype.card (Direction axes)
local notation "a" => seedState S G d order position copies table words
local notation "pr" => seedBirthPrograms S order position W tag sites edges ports table words

/-- The actual persistent birth programs fit their expanded field account. A public
descriptor uses at most the full stored syntax and its private work uses at most
the expanded payload of the very same routed seed. -/
theorem seedBirthPrograms_bankCap (dB : ℕ)
    (hcap : SiteCap (a).route (seedBirthFields W position tag sites edges ports copies dB true) true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB)) :
    SiteCap (a).route (pr).bankFields true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB) := by
  let fields := seedBirthFields W position tag sites edges ports copies dB
  intro tile
  have physical := bankRecords_le (a).pack.layout pr (fields true) true
    (fun v => ⟨(pr v).program.publicNodes_le_staticNodes,Nat.le_add_right _ _⟩)
    (fun v => reduceMove (depth S (d+1) 0) ((a).route.origin v) = tile)
  exact (Nat.add_le_add_left physical 1).trans (hcap tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)

local notation "mass" => initialMass (D:=D) n r d copies headerFactor

local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom

/-- Full expanded cap of the genuine seeded programs bounds the public-history
width loads, including all true copy slabs at the original tile. -/
theorem frozenLeaf_bankCap : SiteCap (a₀).route (old₀).bankFields true mass := by
  have expanded := ((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose_spec.2.1
  exact Boundary.seedBirthPrograms_bankCap S order position W tag sites edges ports table geom dB expanded

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSelectedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords Packing.Inherited Packing.SewnField FieldExport
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 15*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))

include leafRows room baseCap seeds entry in
set_option maxHeartbeats 2200000 in
/-- Any saved terminal returning the actual route and old program extent computes
the complete signed sewing fields, including vacant rows and endpoint validity. -/
theorem compiled_terminalFieldReads (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index)
    {Words : Type} [Fintype Words]
    (route : VerifierNetwork.Frame Words (Pins S start (boundaryShape S start) w T))
    (aux : VerifierNetwork.Frame Words (Fin (boundaryShape S start T).sites × Fin w))
    (y : Words → Bool) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let src := boundFrame (factorEnum D) number cf route aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    let amount := fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size
    route.eval y = s.words → WorkWords.Covers s.rows.site amount aux y →
    CellAddressPhysical.Represents (finalLayout p hosts)
      (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) amount
      s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
      ((withSewnFields src).eval y) ∧
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp F src lane hosts amount geo cover
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (L.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have oldFit (u : L.layout.Site) : incoming L.layout u < 2^w := by
    have covered := (cover.live u).symm.trans_lt (ParseBatchSort.value_lt _)
    exact (prior u).size.symm.le.trans_lt ((Nat.le_add_left _ _ : (prior u).program.incoming ≤ amount u).trans_lt covered)
  have owner (a : FreeBlock R tiles) : hosts.groupOwner a = L.layout.attach ((teamBlocks _ _ count a.1).1,a.2) := by
    simp only [hosts,attachedHosts,BlockHosts.groupOwner,dite_eq_left a.2.isLt]
    exact congrArg L.layout.attach (Prod.ext rfl (Fin.ext rfl))
  have stagedFit (u : L.layout.Site) : amount u + incoming (finalLayout p hosts) u < 2^w := by
    let data := prior.bankFields
    let tile := reduceMove (EnrichedOuter.depth S start T) (s.route.origin u)
    let test := fun z : L.layout.Site => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z) = tile
    have grouped := grouped_records_of_owner G axes d ((fan S)^T) copies count L.layout hosts owner blockPos blockSmall true
      data.prior data.payload test
    have oldCap := C.machine.terminalPrivatePrograms_bankCap rows entry leaf old true B₀ baseCap q tile
    have single := CellAddresses.wireCapacity_le (finalLayout p hosts) id u data.prior data.payload
    have mono := OAI.Computability.BorderVNP.Epoch.localRecords_mono (finalLayout p hosts) true data.prior data.payload
      (fun a (ha : id a=u) => congrArg (fun z => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z)) ha)
    have amountCap : amount u ≤ localRecords L.layout true data.prior data.payload test := by
      have h := InheritedBank.payload_incoming_le L.layout data.prior data.payload u test rfl
      exact (Nat.add_le_add (Nat.le_add_right _ _) (prior u).size.le).trans h
    have newBound := single.trans (mono.trans grouped)
    have budgetBound := (Nat.le_add_left _ 1).trans oldCap
    exact (Nat.add_le_add (amountCap.trans budgetBound) (newBound.trans (Nat.mul_le_mul_left 7 budgetBound))).trans_lt (by omega)
  have newFit (u : L.layout.Site) : incoming (finalLayout p hosts) u < 2^w :=
    (Nat.le_add_left _ _).trans_lt (stagedFit u)
  have ready : RouteRows.Ready (factorEnum D) L s.route.flatten s.rows.flatten s.dummy (route.eval y) :=
    geo.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten
  have checked := TerminalCells.route_represents (factorEnum D) number L s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    route aux y ready amount cover.live cover.hole
  have post := frame_represents p hp L.layout lane hosts _ amount s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F src y
    checked (attachedName offs copies) (attached_name G Fintype.card_pos count L.layout s.rows.site offs names)
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)
  have previous : (withSewnFields src).eval y ∘ Sum.inl = src.eval y := by
    funext z
    simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  refine ⟨post,?_,?_,Views.EndpointData.of_rep _ _ _ _ _ post,oldFit,newFit,?_,stagedFit,?_⟩
  · simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Sum.elim_inr]
    rfl
  · rw [previous]
    exact Views.EndpointData.of_rep _ _ _ _ _ checked
  · intro u
    rw [previous]
    exact checked.stage u
  · intro i
    have eq := congrFun previous (FinalTies.routePresent i)
    change (withSewnFields src).eval y (.inl (FinalTies.routePresent i)) = src.eval y (FinalTies.routePresent i) at eq
    rw [eq]
    exact FinalTies.route_present (factorEnum D) number cf L s.route.flatten s.rows.flatten s.dummy route aux y ready i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSignedPacketGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal
open Packing.Inherited FrozenTape VPVNP.VerifierNetwork
variable {X Geo : Type} [Fintype X] [Fintype Geo] {sites w d res : ℕ}
    (S : Format) (x : ((X ⊕ Fin res) ⊕ S.Output Geo sites w d) → Bool)
private theorem saved_history_read (z : Pins S.Rows S.Payload d) : (saved S).eval x (.inr z) = (history S).eval x z := by
  simp [saved,history]
private theorem saved_width_read (v : Fin sites) (b : Bool) (j : Fin w) :
    (saved S).eval x (.inl (.inr (v,b,j))) = (width S b).eval x (v,j) := by
  simp [saved,width]
end PackedHistoryCircuit.Retained.Terminal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds

variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose

private theorem merged_mask {az ay : Type} [Fintype az] [Fintype ay] {old : ℕ} {Edge : Type}
    (p : FieldExport.Params) (hp : p.Valid) (edge : Edge ↪ Fin old) (occupied : Fin old → az)
    (f : Frame ay az) (y : ay → Bool)
    (live : ∀ i, (withSewnFields f).eval y (.inl (occupied i))=true ↔ i ∈ Set.range edge)
    (i : Fin (old+p.slots)) :
    (withSewnFields f).eval y (FinalTies.sewnPresent p occupied i) = true ↔ i ∈ Set.range (mergedEdges p hp edge) := by
  apply FinalTies.sewn_present p hp edge occupied f y
  intro j
  simpa only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inl] using live j

private theorem castGroupPort_val {a a' : ℕ} (h : a=a') (j : ℕ)
    (v : Fin ((fan S)^j) × Fin a) :
    (finProdFinEquiv v).val = (Flat.portRows j (privatePorts S (finCongr h).toEmbedding j) v).val := by
  subst a'
  exact (fieldIncomingPorts_val S a j v).symm

variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

include pw room hook in
/-- With the frozen native code for this history, the actual signed terminal
provides the post-sewing program tape, all its field addresses, and the
true occupied cable and port masks on the same staged output. -/
theorem reductionHelper4144d07df55c :
    (scp).Image ((hist₁).eval (Sum.elim ((source₂).eval input₁) saved₁))
        ((s₁).rows.site.trans Fin.valEmbedding) (fun v => (rawState v).program) ∧
    CellAddressPhysical.Represents finalN cells₁ (fun v => (rawState v).program.size)
      (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) ∧
    (∀ i, (source₂).eval input₁ (OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)) = true ↔
      i ∈ Set.range edge₁) ∧ ∀ i, true = true ↔ i ∈ Set.range port₁ := by
  have room₂ : 2*(S.publicProgramFactor^T*mass)<2^w := by omega
  have pins := plan.frozen_profile_pins G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit room₂ hook q
  have pin := (pins.2.1 true)
  have row := (Boundary.seedState_rows S G d order position copies table geom).1
  have bounds := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have geo := compiled_terminalFieldReads actual axes d (compiled) seed₀ row key seeds number mass old₀ room
    bounds count cellNumber vf cf hg short pw q route₁ ext₁ input₁ pins.1 pin
  have capPort : ((fan S)^T)*tiles = portCapacity S V T := by
    rw [seedPortCount (D:=D) d]
    simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using (path_count (np:=V) S T 0).symm
  have one : 1 < 2^w := by
    have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
    exact (show 1 ≤ copies*g₁ from Nat.mul_pos copiesPos hg).trans_lt pw
  have earlier : (fun z => saved₁ (.inr z)) = (Retained.Terminal.history epochFormat).eval input₁ := by
    exact funext (Retained.Terminal.saved_history_read epochFormat input₁)
  have savedWidth (i : Fin (boundaryShape S (d+1) T).sites) (b : Bool) (j : Fin w) :
      saved₁ (.inl (.inr (i,b,j))) = (Retained.Terminal.width epochFormat b).eval input₁ (i,j) :=
    Retained.Terminal.saved_width_read epochFormat input₁ i b j
  have idEq : (((s₁).rows.site.trans (F₀).sites).trans Fin.valEmbedding) = (s₁).rows.site.trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  have image := Grid.staged_terminal_joint_image actual Fintype.card_pos count N₀ h₁ hg short F₀ (attachedName offs copies)
    FinalTies.routePresent epochFormat (s₁).rows.site (s₁).rows.edge oldPort prior₁ source₁ input₁ saved₁ geo.2.zero capPort
    (castGroupPort_val (S:=S) (seedPortCount (D:=D) d) T) geo.2.before geo.2.after geo.2.occupied (by rw [earlier,idEq]; exact pins.2.2)
    (fun v b => (congrArg ParseBatchSort.value (funext (savedWidth ((s₁).rows.site v) b))).trans ((pins.2.1 b).live v)) geo.2.stagedRoom one
  rw [idEq] at image
  refine ⟨image,?_,?_,FinalTies.grouped_port_present p₁⟩
  · let runs := fun v => intervals ((sewnRead N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
      (s₁).rows.edge oldPort edge₁ port₁ v) ∘ Fin.cast (prior₁ v).size)
    have after := staged_represents F₁ source₁ finalN (s₁).rows.site edge₁ port₁ cells₁ (fun v => (prior₁ v).program)
      runs input₁ geo.1 geo.2.stagedRoom
    have zero := staged_constant F₁ source₁ input₁ false
    exact widened_represents (stagedFields F₁) finalN cells₁ _ (s₁).rows.site edge₁ port₁ extend (.inr false)
      ((source₂).eval input₁) (zero.trans geo.2.zero) after
  · intro i
    rw [OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.staged_old]
    exact merged_mask p₁ hp₁ (s₁).rows.edge FinalTies.routePresent
      (boundFrame (factorEnum D) cellNumber cf route₁ ext₁) input₁ geo.2.occupied i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.PackedHistoryCircuit
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x
variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds
variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)
local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)
include pw room hook in
theorem solution :
    (scp).Image ((hist₁).eval (Sum.elim ((source₂).eval input₁) saved₁))
        ((s₁).rows.site.trans Fin.valEmbedding) (fun v => (rawState v).program) ∧
    CellAddressPhysical.Represents finalN cells₁ (fun v => (rawState v).program.size)
      (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) ∧
    (∀ i, (source₂).eval input₁ (OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)) = true ↔
      i ∈ Set.range edge₁) ∧ ∀ i, true = true ↔ i ∈ Set.range port₁ := by
  first
  | exact @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.reductionHelper4144d07df55c
  | apply OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.reductionHelper4144d07df55c <;> assumption
end
