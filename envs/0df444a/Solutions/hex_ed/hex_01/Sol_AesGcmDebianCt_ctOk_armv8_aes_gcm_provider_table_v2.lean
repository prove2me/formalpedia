-- Prove2me | solution 1 for AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T09:11:34.016235+00:00
-- url     : https://prove2.me/submissions/e9c9ab54-6e0c-44db-b63c-c26fa1b4b064

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_14.hex_ce.Def_Arm64_Leakage
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Theorems.hex_42.hex_a6.Thm_AesGcmDebianCt_ctCallOk_armv8_aes_gcm_initkey
import Theorems.hex_f9.hex_3b.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_setiv
import Theorems.hex_6a.hex_52.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_aad_update
import Theorems.hex_b3.hex_39.Thm_AesGcmDebianCt_ctCallOk_generic_aes_gcm_cipher_update
import Theorems.hex_59.hex_a6.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_cipher_final
import Theorems.hex_bc.hex_80.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_one_shot

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
end SepProp

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

end Heap











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

end Memory

namespace Heap

end Heap

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

end Arm64
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-! ## Writing -/

end AesGcmFw
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

/-! ## Loops -/

end AesGcmFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Flags of `cmp` -/

end AesGcmFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

end AesCtGoal

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

/-! ## The provider table in the data object -/

theorem table_bytes (pl : Placement) :
    opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[3]'(by decide)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun i => opensslDebianAesGcmCtLib.text.resolve pl
        (((opensslDebianAesGcmCtData[3]'(by decide)).relocs.map (·.sym)).getD i "")).flatMap
        (leBytes 8) := by
  have e3 : opensslDebianAesGcmCtData[3]'(by decide) =
      { sym := "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", align := 8, readOnly := true,
        bytes := opensslDebianAesGcmCtPlacedData3, zeroTail := 0,
        relocs := (opensslDebianAesGcmCtData[3]'(by decide)).relocs } := rfl
  have r3 : (opensslDebianAesGcmCtData[3]'(by decide)).relocs = [
      { off := 0, kind := .abs64, sym := "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 8, kind := .abs64, sym := "ossl_gcm_setiv" },
      { off := 16, kind := .abs64, sym := "ossl_gcm_aad_update" },
      { off := 24, kind := .abs64, sym := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 32, kind := .abs64, sym := "ossl_gcm_cipher_final" },
      { off := 40, kind := .abs64, sym := "ossl_gcm_one_shot" },
      { off := 48, kind := .abs64, sym := "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 56, kind := .abs64, sym := "ossl_gcm_setiv" },
      { off := 64, kind := .abs64, sym := "ossl_gcm_aad_update" },
      { off := 72, kind := .abs64, sym := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 80, kind := .abs64, sym := "ossl_gcm_cipher_final" },
      { off := 88, kind := .abs64, sym := "ossl_gcm_one_shot" }] := rfl
  rw [e3, r3]
  have z : opensslDebianAesGcmCtPlacedData3 = List.replicate 96 0#8 := by
    unfold opensslDebianAesGcmCtPlacedData3; rfl
  have a0 : ∀ t : BitVec 64, addSignedAddr t 0 = t := by
    intro t; simp [addSignedAddr]
  have bl : ∀ t : BitVec 64, bytesLE 8 t = leBytes 8 t := fun _ => rfl
  have l8 : ∀ t : BitVec 64, (leBytes 8 t) = [t.extractLsb' 0 8, t.extractLsb' 8 8,
      t.extractLsb' 16 8, t.extractLsb' 24 8, t.extractLsb' 32 8, t.extractLsb' 40 8,
      t.extractLsb' 48 8, t.extractLsb' 56 8] := fun _ => rfl
  simp only [PlacedLib.patchedData, PlacedLib.patchDataReloc, List.foldl_cons, List.foldl_nil, a0, bl,
    lib_text, z, l8, List.replicate, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append, List.append_nil, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.getD_cons_succ,
    Nat.reduceAdd]

end AesCtGoal
end

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Leakage

/-! ## Determinism of a step -/

/-! ## The observation of one step -/

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesCtGoal
end

section
/-! # Relational contracts: what a caller needs from a callee

`Leakage.ct_subroutine_ok` (the mission's `ctInternalOk` / `ctPublicOk`) cannot be used at a call:
it asks for two entry states that differ only in memory, and it says nothing about the states the
runs return in. The contracts here can be composed. Each is a continuation-passing statement about
two runs (`AesCtGoal.RelOk`): from two call states that agree on `pc`, `sp`, `x30` and the argument
registers, each satisfying the mission's precondition with related public data, the runs are
observationally equivalent provided they are so from any two return states meeting the post.

`Ret c f`: `f` is a return of the call entered at `c` (`pc = c.x30`, `sp` restored, running, code
loaded, `x19`–`x29` as at entry). The post gives each run's memory back with the caller's frame,
and says which public data of the results agree in the two runs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop1 stop2 : State → Prop}

end step

end AesCtGoal
end

section
/-! # The relational contracts the provider functions need from their callees

Preconditions and `Pub` relations are those of the mission's statements (bundle
`AesGcmDebianCt_Spec`), unchanged. Each post gives back, per run, what the caller goes on to use,
and states the equalities between the two runs that a later call or branch needs.

The offsets are those of the functions in the library's text block. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

/-! ## `aes_v8_set_encrypt_key` (called by `initkey`, with valid arguments) -/

/-! ## `CRYPTO_gcm128_init` -/

/-! ## `CRYPTO_gcm128_setiv` and `_aad` -/

/-! ## `CRYPTO_gcm128_tag` and `_finish` -/

/-! ## `generic_aes_gcm_cipher_update` -/

/-! ## The provider functions proved here and called by `ossl_gcm_one_shot` -/

end AesCtGoal
end

section
/-! # The engine bytes of a provider context: public data in and out of a `gcm128` call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## The statements' preconditions, unfolded -/

end AesCtGoal
end

section
/-! # The callee and wrapper contracts with the posts of bundle `AesGcmDebianCt_Calls`

The goal's six table entries are `ctCallOk` / `ctPublicCallOk` with the bundle's posts (decision
GOALC). The contracts here are `AesCtGoal.CallCT` (by text offset) with those posts, and
`ctCallOk_of_call` turns one into the bundle's judgment. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

variable {pl ex}

end AesCtGoal
end

section
/-! # The provider table: the goal's first conjunct -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes)

theorem table_conjunct (pl : Placement) :
    (lib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map
        (fun d => (lib.patchedData pl d).take 48) =
      some (["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
        "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
        "ossl_gcm_cipher_final", "ossl_gcm_one_shot"].flatMap fun f => bytesLE 8 (lib.fnAddr pl f)) := by
  have hf : lib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro") =
      some (opensslDebianAesGcmCtData[3]'(by decide)) := by
    have hd : lib.data = opensslDebianAesGcmCtData := by unfold lib opensslDebianAesGcmCtLib; rfl
    have e : opensslDebianAesGcmCtData = [opensslDebianAesGcmCtData[0]'(by decide),
        opensslDebianAesGcmCtData[1]'(by decide), opensslDebianAesGcmCtData[2]'(by decide),
        opensslDebianAesGcmCtData[3]'(by decide)] := rfl
    have n0 : ((opensslDebianAesGcmCtData[0]'(by decide)).sym ==
        "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro") = false := by decide +kernel
    have n1 : ((opensslDebianAesGcmCtData[1]'(by decide)).sym ==
        "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro") = false := by decide +kernel
    have n2 : ((opensslDebianAesGcmCtData[2]'(by decide)).sym ==
        "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro") = false := by decide +kernel
    have n3 : ((opensslDebianAesGcmCtData[3]'(by decide)).sym ==
        "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro") = true := by decide +kernel
    rw [hd]
    refine (congrArg (List.find? _) e).trans ?_
    simp only [List.find?_cons, n0, n1, n2, n3]
  refine (congrArg (Option.map _) hf).trans ?_
  refine congrArg some ?_
  change (opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[3]'(by decide))).take 48 =
    ["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
      "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
      "ossl_gcm_cipher_final", "ossl_gcm_one_shot"].flatMap fun f =>
        bytesLE 8 (opensslDebianAesGcmCtLib.fnAddr pl f)
  rw [table_bytes]
  have r3 : (opensslDebianAesGcmCtData[3]'(by decide)).relocs.map (·.sym) =
      ["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
       "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
       "ossl_gcm_cipher_final", "ossl_gcm_one_shot",
       "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv", "ossl_gcm_aad_update",
       "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_cipher_final",
       "ossl_gcm_one_shot"] := rfl
  have key : ∀ f ∈ ["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
        "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
        "ossl_gcm_cipher_final", "ossl_gcm_one_shot"],
      opensslDebianAesGcmCtLib.text.resolve pl f = opensslDebianAesGcmCtLib.fnAddr pl f := by
    intro f hf
    have : (lookup f opensslDebianAesGcmCtText.symbols).isSome = true := by
      have all : (["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
        "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
        "ossl_gcm_cipher_final", "ossl_gcm_one_shot"].all fun f =>
          (lookup f opensslDebianAesGcmCtText.symbols).isSome) = true := by decide +kernel
      exact List.all_eq_true.mp all f hf
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp this
    rw [fnAddr_of ho, lib_text]
    unfold CodeBlock.resolve
    rw [ho]
  rw [r3]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.flatMap_cons, List.flatMap_nil]
  rw [key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp),
    key _ (by simp), show ∀ t : BitVec 64, bytesLE 8 t = leBytes 8 t from fun _ => rfl]
  have l8 : ∀ t : BitVec 64, ∃ a b c d e f g h : BitVec 8, leBytes 8 t = [a, b, c, d, e, f, g, h] :=
    fun t => ⟨_, _, _, _, _, _, _, _, rfl⟩
  have step : ∀ (t : BitVec 64) (n : Nat) (rest : List (BitVec 8)),
      (leBytes 8 t ++ rest).take (n + 8) = leBytes 8 t ++ rest.take n := by
    intro t n rest
    obtain ⟨a, b, c, d, e, f, g, h, E⟩ := l8 t
    rw [E]; rfl
  rw [step _ 40, step _ 32, step _ 24, step _ 16, step _ 8, step _ 0, List.take_zero]
  rfl

end AesCtGoal
end

section
/-! # The goal _v2 from the table conjunct, the five wrapper pieces and the update milestone -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw

theorem goal_v2_of_pieces :
    (∀ pl : Placement,
      (lib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map
          (fun d => (lib.patchedData pl d).take 48) =
        some (["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
          "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
          "ossl_gcm_cipher_final", "ossl_gcm_one_shot"].flatMap fun f => bytesLE 8 (lib.fnAddr pl f))) ∧
    ctCallOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" 3 provInitkeyPre
      provInitkeyPub provInitkeyPost ∧
    ctPublicCallOk "ossl_gcm_setiv" 3 (provBytesPre 96) provBytesPub (provBytesPost 96) ∧
    ctPublicCallOk "ossl_gcm_aad_update" 3 (provBytesPre 80) provBytesPub (provBytesPost 80) ∧
    ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre
      provUpdatePub provUpdatePost ∧
    ctPublicCallOk "ossl_gcm_cipher_final" 2 provFinalPre provFinalPub provFinalPost ∧
    ctPublicCallOk "ossl_gcm_one_shot" 8 provOneShotPre provOneShotPub provOneShotExitsPost :=
  ⟨table_conjunct, ctCallOk_armv8_aes_gcm_initkey, ctPublicCallOk_ossl_gcm_setiv,
    ctPublicCallOk_ossl_gcm_aad_update, ctCallOk_generic_aes_gcm_cipher_update,
    ctPublicCallOk_ossl_gcm_cipher_final, ctPublicCallOk_ossl_gcm_one_shot⟩

end AesCtGoal
end

open AesGcmDebianCt Arm64 Arm64.Obj in
theorem solution : type_of% @AesCtGoal.goal_v2_of_pieces := @AesCtGoal.goal_v2_of_pieces
