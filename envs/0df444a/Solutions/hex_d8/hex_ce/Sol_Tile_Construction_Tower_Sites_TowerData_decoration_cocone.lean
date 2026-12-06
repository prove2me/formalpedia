-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.decoration_cocone
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:07:25.24034+00:00
-- url     : https://prove2.me/submissions/cbd7568b-dd8a-4a48-bfd7-ad4884668483

import Definitions.hex_3a.hex_86.Def_Tile_Construction_Tower_EmbeddingEarly

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Tower.PointedReindex
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PointedReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section MapA

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

end MapA

section Registration

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

end Registration

section Deco

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

theorem commit_reindex_rel {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood Good
        (commitAtom c cell member).ref) :
    CertificateTransport.Commit rk c (commit_reindex hlook hlt hy c hg) := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,Tile.Construction.Tower.WitnessTransfer.transfer_selection _ _,
    Tile.Construction.Tower.WitnessTransfer.transfer_cells _ _,?_⟩
  intro cell oldMember newMember
  with_unfolding_all exact ⟨rfl,rfl,rfl⟩

theorem decoration_reindex_rel {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
        Good (commitAtom c cell member).ref) :
    CertificateTransport.Decoration rk d (decoration_reindex hlook hlt hy d hg) := by
  cases d with
  | same e => exact ⟨rfl,rfl,trivial⟩
  | represented c => exact ⟨rfl,rfl,commit_reindex_rel hlook hlt hy c (hg c rfl)⟩

end Deco

end

end Tile.Construction.Tower.PointedReindex



end

-- source: Tile.Construction.Tower.Embedding
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

theorem commit_factor {ownerA ownerB ownerC : Position 2}
    {oldCommit : DecoratedCommit before a ownerA}
    {midCommit : DecoratedCommit intermediate b ownerB}
    {newCommit : DecoratedCommit after c ownerC} (f g : Nat → Nat)
    (leading : CertificateTransport.Commit f oldCommit midCommit)
    (canonical : CertificateTransport.Commit (g ∘ f) oldCommit newCommit) :
    CertificateTransport.Commit g midCommit newCommit := by
  unfold CertificateTransport.Commit at leading canonical ⊢
  obtain ⟨oa,ta,sa,ca,aa⟩ := leading
  obtain ⟨oc,tc,sc,cc,ac⟩ := canonical
  refine ⟨oc.trans oa.symm,tc.trans ta.symm,sc.trans sa.symm,cc.trans ca.symm,?_⟩
  intro cell hm hn
  have ho : oldCommit.commit.witness.ContainsCell cell := by
    simpa only [ExactDecoderWitness.ContainsCell,ca] using hm
  exact atom_factor f g (aa cell ho hm) (ac cell ho hn)

theorem decoration_factor {parentA childA parentB childB parentC childC : Position 2}
    {oldDecoration : ParentDecoration before a parentA childA}
    {midDecoration : ParentDecoration intermediate b parentB childB}
    {newDecoration : ParentDecoration after c parentC childC} (f g : Nat → Nat)
    (leading : CertificateTransport.Decoration f oldDecoration midDecoration)
    (canonical : CertificateTransport.Decoration (g ∘ f) oldDecoration newDecoration) :
    CertificateTransport.Decoration g midDecoration newDecoration := by
  unfold CertificateTransport.Decoration at leading canonical ⊢
  obtain ⟨pa,ca,leading⟩ := leading
  obtain ⟨pc,cc,canonical⟩ := canonical
  refine ⟨pc.trans pa.symm,cc.trans ca.symm,?_⟩
  cases oldDecoration <;> cases midDecoration <;> cases newDecoration <;>
    first | trivial | exact leading.elim | exact canonical.elim |
      exact commit_factor f g leading canonical

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

end Factor

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- A shared occurrence has the same physical position at both stages. -/
theorem pos_of_occL_eq {n s : Nat} {o : T.Occ n} {q : T.Occ s}
    (h : T.occL s q = T.occL n o) : T.pos s q = T.pos n o := by
  have he := congrArg (fun y => (T.LH.placement y).position) h
  simpa only [T.placement_occL,pos] using he

/-- A represented parent decoration factors to its fixed canonical transport. -/
theorem decoration_transport {n s : Nat} (o p : T.Occ n) (q r : T.Occ s)
    (hc : T.pos s q = T.pos n o) (hp : T.pos s r = T.pos n p)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (snapParent : ((T.cs s).raw.parent q).atom.ref = .birth (T.rk s r))
    {finish : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed finish} {child : H.NonseedOccurrence}
    {parentOwner childOwner : Position 2} (decoration :
        ParentDecoration H child parentOwner childOwner)
    (canonical : CertificateTransport.Decoration (T.g s)
      ((T.cs s).ancestry.represented_parent q r snapParent) decoration) :
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent) decoration := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have ho := T.iter_occ_of_pos n k hc
    have hpar := T.iter_occ_of_pos n k hp
    cases ho
    cases hpar
    have hnext := (T.iter n k).parent_occurrence o p oldParent
    have hd := (T.iter n k).parent_decoration o p oldParent hnext
    have hcomp := decoration_comp (T.iter n k).history.rankMap (T.g (n+k)) hd canonical
    rw [T.g_iter] at hcomp
    exact hcomp
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have ho := T.iter_occ_of_pos s k hc.symm
    have hpar := T.iter_occ_of_pos s k hp.symm
    cases ho
    cases hpar
    have hnext := (T.iter s k).parent_occurrence q r snapParent
    have hd := (T.iter s k).parent_decoration q r snapParent hnext
    apply decoration_factor (T.iter s k).history.rankMap (T.g (s+k)) hd
    rw [T.g_iter]
    exact canonical

theorem decoration_snapshot (y p : T.LH.NonseedOccurrence)
    (hp : (T.rawL.parent y).atom.ref = .birth (T.LH.rank p)) :
    CertificateTransport.Decoration (T.g (T.NY y))
      ((T.cs (T.NY y)).ancestry.represented_parent (T.XY y) (T.parentOfL y p hp)
        (T.parentOfL_spec y p hp).1)
      (T.ancL.represented_parent y p hp) := by
  exact Tile.Construction.Tower.HseKeptAncestry.decoration_cast_rel _ _ _ _
    (Tile.Construction.Tower.PointedReindex.decoration_reindex_rel (T.lookY y) (T.ltY y)
        (T.rank_snap y)
      _ (T.decoration_good (T.lsite y).2 _))

theorem decoration_cocone_proof (n : Nat) (o p : T.Occ n)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (newParent : (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p))) :
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent)
      (T.ancL.represented_parent (T.occL n o) (T.occL n p) newParent) := by
  apply T.decoration_transport o p (T.XY (T.occL n o))
    (T.parentOfL (T.occL n o) (T.occL n p) newParent) _ _ oldParent
    (T.parentOfL_spec (T.occL n o) (T.occL n p) newParent).1 _
    (T.decoration_snapshot (T.occL n o) (T.occL n p) newParent)
  · change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
    rw [T.snapOcc_pos,T.lsite_occL]
    rfl
  · exact T.pos_of_occL_eq (T.parentOfL_spec (T.occL n o) (T.occL n p) newParent).2.symm

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms atom_factor

open Tile.Construction.Tower.Sites in
#print axioms commit_factor

open Tile.Construction.Tower.Sites in
#print axioms decoration_factor

open Tile.Construction.Tower.Sites in
#print axioms TowerData.source_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.parent_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.direction_cocone



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Tower.RecordReindex in
open Tile.Construction.Tower.RecipeReindex in
open Tile.Construction.Tower.HseKeptMaterials in
open Tile.Construction.Tower.LineageTransport in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) (n : Nat) (o p : T.Occ n)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (newParent : (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p))),
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent)
      (T.ancL.represented_parent (T.occL n o) (T.occL n p) newParent) :=
  @Tile.Construction.Tower.Sites.TowerData.decoration_cocone_proof
end
