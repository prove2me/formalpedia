-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:56:48.366259+00:00
-- url     : https://prove2.me/submissions/bc843a20-7e70-473c-b772-3241d7737879

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Theorems.hex_93.hex_a4.Thm_Tile_Construction_Travel_TrvComponentOrient_route_cases
import Theorems.hex_12.hex_63.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented
import Theorems.hex_91.hex_54.Thm_Tile_Construction_Passes_Tdm_CrossOrient_LftClean_receiving
import Theorems.hex_67.hex_3c.Thm_Tile_Construction_Passes_Delay_StructuralNorthSpellingInj_north_preimage
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_41.hex_67.Thm_Tile_Construction_Passes_Tdm_LabelDir_station_oriented
import Theorems.hex_a2.hex_d5.Thm_Tile_Construction_Passes_Tdm_StationRegistration_DelayFields_boundary_ne
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_e6.hex_4f.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdn_no_tilde
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

theorem stock :
    family.stock = Finset.univ.biUnion fun q : Params =>
      baseFamily.stock.image (GlueLift.liftTile (relabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (relabel q) t) baseFamily

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

theorem noExitWire_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoExitWire (guideTile μ p s i) := by
  intro e g hg hf
  simp only [guideTile] at hf
  split_ifs at hf <;> first
    | exact exitWireLabel_false hf rfl hg
    | contradiction

theorem nativeReturn_exit_blank (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    x.2 e ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noExitWire_nativeReturnPath μ p s b x hp e g hg
  · obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp ht
    cases p <;> simp [evenLoTail,oddLoTail] at hr
    · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]
    · rcases hr with ⟨rfl,rfl⟩
      rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]

theorem noExitWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k)
    (hn : ∀ i, r ≠ .prefix i) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    roleTile μ p k r e ≠ some g := by
  have exclude : ∀ l, isExitWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i => exact False.elim (hn i rfl)
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact exitWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      rcases he with rfl | rfl <;> simp [zm,ym,zp] at hd

/-- On an exit-receiver face, the complete family reduces to reader roles
or keyed prefix roles. Other station/route sources are excluded structurally. -/
theorem exit_wire_source (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock)
    (e : Direction 3) (he : e = zm ∨ e = ym) (g : Label)
    (hg : isExitWire g = true) (hf : t e = some g) :
    (∃ μ p s b r, t = readerTile μ p s b r) ∨
    (∃ (μ : Mode) (p : Parity) (u : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState),
      ∃ i, t = prefixTile μ p (keyOf u.val) 31 0 i) := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hr | hs) | ht) | hg₀) | hfork
    · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
      exact Or.inl ⟨μ,p,s,b,r,(congrArg Prod.snd heq).symm⟩
    · exact False.elim (noExitWire_nativeStorePiece μ p s b (q,t) hs e g hg hf)
    · exact False.elim (nativeReturn_exit_blank μ p s b (q,t) ht e he g hg hf)
    · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg₀
      exact False.elim (noExitWire_guideTile μ p (delta s b).2 i e g hg
        ((congrFun (congrArg Prod.snd heq) e).trans hf))
    · have heq : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [heq] at hf
      rcases he with rfl | rfl <;> simp [forkTile,zm,ym,xm,zp,yp] at hf
  · obtain ⟨⟨⟨μ,p,u⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf u.val) r = t at heq
    by_cases hp : ∃ i, r = .prefix i
    · obtain ⟨i,rfl⟩ := hp
      exact Or.inr ⟨μ,p,u,i,heq.symm⟩
    · exact False.elim (noExitWire_roleTile μ p (keyOf u.val) r
        (by intro i hi; exact hp ⟨i,hi⟩) e he g hg ((congrFun heq e).trans hf))

theorem prefix_no_launch (μ ν : Mode) (p q : Parity)
    (k : DKey) (next : DState) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3) :
    prefixTile μ p k 31 0 i e ≠ some (.north ν (.lo q next 3)) := by
  apply serialTile_ne_face
  · intro h; cases h
  · intro n; cases k <;> intro h <;> cases h
  · intro d l hf hd
    cases k with
    | idle ph => simp [prefixFinal] at hf; rcases hf with ⟨rfl,rfl⟩; intro h; cases h
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hf <;> rcases hf with ⟨rfl,rfl⟩ <;> intro h <;> cases h
    | dormant => simp [prefixFinal] at hf

/-- The next-reader launch fibre in the complete operational stock. Every
control state has its reader tile, independent of predecessor reachability. -/
theorem delayFamily_launch_fibre (μ : Mode) (p : Parity) (next : DState) :
    delayFamily.fibre zm (some (.north μ (.lo p next 3))) =
      {Tile.Construction.Passes.Delay.Driver.luTile μ p next} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht zm (Or.inl rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp [readerTile,zm,xm,xp,ym,yp,zp] at hf
      case branchBack =>
        cases b <;> simp [zm, ym, yp] at hf
      rcases hf with ⟨rfl,rfl,rfl⟩
      exact Finset.mem_singleton.mpr rfl
    · exact False.elim (prefix_no_launch ν μ q p (keyOf u.val) next i zm hf)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,next,false,readerPos false .lu,?_⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨.lu,by simp,rfl⟩
    · simp [Tile.Construction.Passes.Delay.Driver.luTile,readerTile]

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> ((repeat (first | apply sourcePrefix_append | decide)))

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

end Tile.Construction.Passes.Delay.DepositRepairContacts



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- **A surviving v7g family tile is installed in the same family.** -/
theorem mem_installed_family_of_old {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {y : PhysicalTile 3 String}
    (hy : y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock)
    (hd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y) :
    y ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock :=
  (mem_installed_family_iff k y).2
    ⟨y, hy, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem lft_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock =
      Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock.image
          (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0Four.lftTagged, Tile.Construction.Family.F0TaggedCore.plainTagged,
        Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem ordered_sub (p b : Bool) (m : MoveL) (hm : m ∈ orderedStationN p b) : m ∈ stationN p b := by
  unfold stationN
  exact List.mem_append_left _ (List.mem_append_left _ hm)

theorem moved_mem (p b : Bool) (m : MoveL) (hm : m ∈ nativeStationN p b) :
    outerBaseMoveN p b m ∈ orderedStationN p b := by
  unfold orderedStationN
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  split_ifs <;> simp

theorem north_at (p b : Bool) : ∃ m ∈ nativeStationN p b, m.1 = northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem return_at (p b : Bool) :
    ∃ m ∈ nativeStationN p b, m.1 = returnAfter p ∧ m.1 ≠ northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem bridge_mem (p b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    ∃ m ∈ stationN p b, m.2 = bridgeTileN p b c k := by
  cases c with
  | north =>
    obtain ⟨m, hm, hpos⟩ := north_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
        bridgeTileN p b .north k),
      ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | returning =>
    obtain ⟨m, hm, hpos, hne⟩ := return_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
      bridgeTileN p b .returning k), ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_neg hne, if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Passes.Tdm.StationRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode modeSpell guidePortSpell)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.StructJ (readerN storeN returningN returnTileN loTailN rawNativeN patchLo3N bridge0N bridge1N nativeStationN outerBaseMoveN bridgeTileN shearBridgeTileN northCrossedN returnCrossedN orderedStationN northBridgeMovesN returnBridgeMovesN stationN entsN entsN_map relabel_tile2N relabel_tile3N relabel_setFace)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL Ent guidePieceL guideTileL forkTileL)

theorem reader_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j μ p b =
        (readerN b).map (relabelMove (spellM j μ p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem store_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j μ p b =
        (storeN p b).map (relabelMove (spellM j μ p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, storeN, relabelMove, relabel_tile2N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j μ p b =
      (returningN p b).map (relabelMove (spellM j μ p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellM j μ p b)]
  rfl

theorem loTail_eq (j : Pass) (μ : Mode) (p : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j μ p = (loTailN p).map
        (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdm.North.loTail, loTailN, relabelMove, relabel_tile2N,
    spellM, spellBaseM] <;> rfl

theorem loTail_eq' (j : Pass) (μ : Mode) (p b : Bool) :
    (loTailN p).map (relabelMove (spellM j μ p b)) =
      (loTailN p).map (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellM, spellBaseM]

theorem rawNative_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j μ p b =
      (rawNativeN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j μ p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (μ : Mode) (p b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q (relabel (spellM j μ p b) t) =
      relabel (spellM j μ p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

theorem withFace_bridge (j : Pass) (μ : Mode) (p b : Bool) (t : PhysicalTile 3 LL)
    (d : Direction 3) (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellM j μ p b) t) d
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b k o)) =
      relabel (spellM j μ p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j μ p b =
      (nativeStationN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdm.North.bridge0,
      Tile.Construction.Passes.Tdm.North.bridge1, bridge0N, bridge1N, relabel_tile2N, spellM,
          spellBaseM] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b
        (relabelMove (spellM j μ p b) m) =
      relabelMove (spellM j μ p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove, outerBaseMoveN, relabelMove]
  rw [show Tile.Construction.Passes.Tdm.StationShear.northBefore =
      Tile.Construction.Passes.Tdn.Station.northBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.northAfter =
        Tile.Construction.Passes.Tdn.Station.northAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnBefore =
        Tile.Construction.Passes.Tdn.Station.returnBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnAfter =
        Tile.Construction.Passes.Tdn.Station.returnAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.outerShift =
        Tile.Construction.Passes.Tdn.Station.outerShift from rfl]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem shearBridge_relabel (j : Pass) (μ : Mode) (p b : Bool) (crossed : LL) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellM j μ p b) (shearBridgeTileN crossed k i o) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellM j μ p b crossed) k i o := by
  funext e
  simp only [relabel, shearBridgeTileN, tile2L, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

theorem bridgeTile_north (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .north k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .north k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

theorem bridgeTile_return (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .returning k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .returning k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

theorem stationN_ent (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellM j μ p b) m.2 = strTileM j μ p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

theorem base_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBaseFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm := List.getElem_mem i.isLt
  change _ ∈ (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b).map
    (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b) at hm
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hm
  rw [nativeStation_eq] at hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
  rw [outerBaseMove_relabel] at he
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b _
    (Tile.Construction.Passes.Tdn.StationOrient.ordered_sub p b _
        (Tile.Construction.Passes.Tdn.StationOrient.moved_mem p b m0 hm0))
  refine ⟨j, μ, p, b, en, hen, ?_⟩
  change ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b)[i.val]'i.isLt).2 = _
  rw [← hen', ← he]
  rfl

theorem bridge_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBridgeFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, c, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change ∃ j' μ' p' b' en, en ∈ entsN p' b' ∧
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b c k = strTileM j' μ' p' b' en
  cases c with
  | north =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .north k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_north]
  | returning =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .returning k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_return]

theorem guide_tile (j : Pass) (μ : Mode) (p b : Bool) (i : Fin 63) :
    GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i) =
      relabel (spellM j μ p b) (guideTileL i) := by
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem guide_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rw [Tile.Construction.Passes.Tdm.PassFamily.Guide.stock] at ht
  obtain ⟨⟨j, μ, p⟩, -, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  have hm : ((pos (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.2 : Position 3), guideTileL i) ∈
          stationN p false := by
    unfold stationN
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
    (Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.gen i) = _
  rw [← hen']
  exact guide_tile j μ p false i

theorem fork_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p =
        relabel (spellM j μ p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm]
  split_ifs <;> rfl

theorem fork_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨j, μ, p⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm : ((pos 31 1 0 : Position 3), forkTileL) ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p = _
  rw [← hen', fork_eq j μ p false]

/-- **Every TDM station, bridge, guide and fork tile is a station entry tile.** -/
theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rcases ht with ht | ht | ht
  · rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact base_cases t ht
    · exact bridge_cases t ht
  · exact guide_cases t ht
  · exact fork_cases t ht

end Tile.Construction.Passes.Tdm.StationRef



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem tdn_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock =
      Tile.Construction.Family.F0Tdn.componentFamily.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent, Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0.tdnTagged, Tile.Construction.Family.F0TaggedCore.plainTagged, Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

attribute [local irreducible] Avoid

theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_port_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : Avoid '~' (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) :
    (∃ m, l = Tile.Construction.Prefix.WorkingReset.namespaceReset m) ∨
      l = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ l =
          Tile.Construction.Prefix.WorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases Tile.Construction.Prefix.WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases Tile.Construction.Prefix.WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem noHash_append {s t : String} (hs : NoHash s) (ht : NoHash t) : NoHash (s++t) := by
  simpa only [NoHash,String.toList_append,List.mem_append,not_or] using And.intro hs ht

theorem query_frame (g : Label) (hg : RouteQuery g) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          j := by
  cases g with
  | route mu p key port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | west w =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | _ => cases hg

theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

theorem retained_route (g : Label) (hg : RetainedQuery g) : RouteQuery g := by
  cases g <;> try cases hg
  all_goals trivial

theorem head_append (h : String) (hh : h ∈ retainedHeads) (rest : String) :
    Tile.Construction.Family.OwnedCore.HeadIn retainedHeads (h++rest) :=
  ⟨h,hh,by rw [String.toList_append]; exact List.prefix_append _ _⟩

theorem retained_head (g : Label) (hg : RetainedQuery g) (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn retainedHeads
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  rw [query_frame g (retained_route g hg) j]
  suffices h : Tile.Construction.Family.OwnedCore.HeadIn retainedHeads
      (Tile.Construction.Passes.Delay.Spelling.spell g) from
    h.append _
  have hmem (n : Fin 7) : retainedHeads[n.val] ∈ retainedHeads := List.getElem_mem n.isLt
  cases g with
  | route mu p k port =>
    cases port with
    | lowerStart first =>
      exact ((((((((head_append "c43-r1-reset-lower[" (hmem 0)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (if first then "first" else "middle")).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | upperStart =>
      exact ((((((head_append "c43-r1-reset-upper[" (hmem 1)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | lowerEdge first n =>
      exact ((((((((((head_append "c43-r1-edge[lower," (hmem 2)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (if first then "first" else "middle")).append ",").append (toString n)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | headEdge n =>
      exact ((((((((head_append "c43-r1-edge[head," (hmem 3)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (toString n)).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | _ => cases hg
  | west w =>
    rcases w with ⟨mu,p,k,port⟩
    cases port with
    | entrance =>
      exact ((((((head_append "c43-r1-reset-west-in[" (hmem 4)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | edge n =>
      exact ((((((((head_append "c43-r1-edge[west," (hmem 5)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (toString n.val)).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | arrive =>
      exact ((((((head_append "c43-r1-reset-arrive[" (hmem 6)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
  | _ => cases hg

theorem retained_seam_sep : ∀ p ∈ Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p retainedHeads := by decide

theorem grammar_retained_empty {P : List String}
    {k : Tile.Construction.Labels.Inventory.Fam}
    (hG : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (hsep : ∀ p ∈ P, Tile.Construction.Family.OwnedCore.Sep p retainedHeads)
    (g : Label) (hg : RetainedQuery g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar hG hsep retained_seam_sep
    t hs e _ hf (retained_head g hg r)

/-- All original catalogue constructors handled by the existing fine source
stem grammars. Q6E, Z10B and the composite F family are deliberately handled
by their precise source serializers instead of their coarser head catalogues. -/
theorem catalog_retained_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (g : Label) (hg : RetainedQuery g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  cases k with
  | bgate j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar
                  j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                 (by decide +kernel)))) g hg r e
  | bgateSide s j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | cbp s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | cdprime j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | drp j => exact grammar_retained_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar
              j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                             (by decide +kernel)))) g hg r e
  | fan s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | fup s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | leg j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | originGate j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | originProbeRace j => exact grammar_retained_empty
                          (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
                          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                      (by decide +kernel)))) g hg r e
  | originRetCd j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | originSeal j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | q6d j => exact grammar_retained_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar
              j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                             (by decide +kernel)))) g hg r e
  | q6eStitch j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | race55 j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar
                  j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                 (by decide +kernel)))) g hg r e
  | ret j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | retSide s j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) g hg r e
  | seed => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) g hg r e
  | f j | q6e j | z10b j => cases hk

open Tile.Construction.Prefix.EvenSourceLabels

open Tile.Construction.Prefix.EvenSourceLabels in
theorem q6_closed (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | (open Tile.Construction.Prefix in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                              (by (open Tile.Construction.Prefix in (
                                                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))))

theorem noY_nat (n : Nat) : 'Y' ∉ (toString n).toList := by
  intro h
  have digits : 'Y' ∈ Nat.toDigits 10 n := by simpa using h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'Y' digits
  contradiction

theorem noY_frame (s : String) (hs : 'Y'∉s.toList) (j : Fin 4) :
    'Y'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noY_nat j.val⟩⟩

/-- Operational north spelling determines the original typed label and
its actual tag frame. The intrinsic TRAVEL gate remains a separate source. -/
theorem dly_lo_preimage (a : Label) (mu : Mode) (p : Parity) (state : DState)
    (n : Nat) (j r : Fin 4)
    (equal : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j=
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state n)) r) :
    a=.north mu (.lo p state n) ∧ j=r := by
  have hr : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j)=
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell (.north mu (.lo p state n))).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell (.north mu (.lo p state n))).2+r) :=
            equal
  obtain ⟨base,frame⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell (.north mu (.lo p state n)))
        hr
  have typed : a=.north mu (.lo p state n) := by
    cases a with
    | gate nu q =>
      have closed : Tile.Construction.Labels.SourceLabelGrammar.Closed
          (Tile.Construction.Family.F0DelayTagged.gateBase nu q) := by
        unfold Tile.Construction.Family.F0DelayTagged.gateBase
        rw [show (",3]]]" : String)=",3]]"++"]" from rfl,← String.append_assoc]
        exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _
      have ne:=Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed
        (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state n)) mu _ closed 0 0
      apply False.elim
      apply ne
      rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
      exact congrArg (fun x=>Tile.Construction.Labels.SourceSpell.frame x 0) base.symm
    | north nu port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | guide nu q next port =>
                        exact
                            Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage
                            _ mu (.lo p state n) base
    | excursion nu q key port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | resetStart nu q key =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | west w => exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
                    (.lo p state n) base
    | route nu q key port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
  subst a
  exact ⟨rfl,by simpa only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.snd,zero_add]
                  using frame⟩

/-- Full native receiver and matching physical frame for the final head
port, prior to the foreign-generator and repair-stock folds. -/
theorem dly_lo_component_fibre (mu : Mode) (p : Parity) (state : DState)
    (j r : Fin 4) (t : PhysicalTile 3 String) :
    t∈(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) ↔
    j=r ∧ t=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state) := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    obtain ⟨u,hu,rfl⟩:=(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
        stock
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
    obtain ⟨g,hg,spell⟩:=Option.map_eq_some_iff.mp face
    obtain ⟨rfl,rfl⟩:=dly_lo_preimage g mu p state 3 j r spell
    have rz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm=zm := by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir j).injective
      rw [Equiv.apply_symm_apply]
      exact (show (Tile.Construction.Family.FrameAction.standard String).rotDir j zm=zm from by
        have h:=Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j zp
        rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
        exact h).symm
    rw [rz] at hg
    have native:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,hg⟩
    rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre] at native
    have equal:=Finset.mem_singleton.mp native
    exact ⟨rfl,congrArg (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j) equal⟩
  · rintro ⟨rfl,rfl⟩
    have native : Tile.Construction.Passes.Delay.Driver.luTile mu p state∈
        Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre zm
            (some (.north mu (.lo p state 3))) := by
      rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre]
      exact Finset.mem_singleton_self _
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp native
    refine Tile.Construction.Family.Family.mem_fibre.mpr
        ⟨(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j _).mpr ⟨_,stock,rfl⟩,
        ?_⟩
    have rz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm=zm := by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir j).injective
      rw [Equiv.apply_symm_apply]
      have h:=Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j zp
      rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
      exact h.symm
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,rz,face]
    rfl

theorem lo3_frame (mu : Mode) (p : Parity) (state : DState) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.NorthSpelling.spell
          mu (.lo p state 3)) j := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j

theorem lo3_has_Y (mu : Mode) (p : Parity) (state : DState) :
    'Y'∈(Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList := by
  obtain ⟨tail,equal⟩:=Tile.Construction.Passes.Delay.DepositCatalogSources.sourcePrefix_factor _ _
      (Tile.Construction.Passes.Delay.DepositFBoundary.dly_state_prefix state)
  have stateY : 'Y'∈(Tile.Construction.Passes.Delay.Control.stateName state).toList := by
    rw [equal,String.toList_append]
    exact List.mem_append_left _ (by decide)
  have sourceY : 'Y'∈(Tile.Construction.Passes.Delay.Control.sourceStateName p state).toList := by
    unfold Tile.Construction.Passes.Delay.Control.sourceStateName
    rw [String.toList_append]
    exact List.mem_append_right _ stateY
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell
    Tile.Construction.Passes.Delay.NorthSpelling.northBase
  simp only [String.toList_append,List.mem_append]
  tauto

theorem lo3_has_tilde (mu : Mode) (p : Parity) (state : DState) :
    '~'∈(Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem noTilde_nat (n : Nat) : '~'∉(toString n).toList := by
  intro h
  have digit:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '~' (by simpa using h)
  exact (by decide : ('~' : Char).isDigit≠true) digit

theorem noTilde_frame (s : String) (hs : '~'∉s.toList) (j : Fin 4) :
    '~'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noTilde_nat j.val⟩⟩

theorem noTilde_lo3_apart (s : String) (hs : '~'∉s.toList) : Lo3Apart s := by
  intro mu p state r j equal
  have hq : '~'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r).toList := by
    rw [lo3_frame,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (lo3_has_tilde mu p state)
  apply noTilde_frame s hs j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,← equal]
  exact hq

/-- The complete original LIFT1/COPY source has no Y on any occupied face,
while every DLY LO state keeps its literal DLY state field. -/
theorem lft_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : Lo3TileApart t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  have receiving : ∃d,Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft l d := by
    by_cases same : e=d
    · subst e
      exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hd⟩:=receiving
  have clean : 'Y'∉l.toList:=Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y'
      (Or.inr rfl) hd
  intro mu p state r j equal
  have hq : 'Y'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r).toList := by
    rw [lo3_frame,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (lo3_has_Y mu p state)
  apply noY_frame l clean j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,← equal]
  exact hq

theorem lft_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Lift.Lft1ComponentOrient.lft_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply lft_lo3_source_apart u hu _ l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

/-- Every actual TDN station and emitted route face retains the checked
mode-free source relation, including its genuine Q6SER final launch. -/
theorem tdn_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Family.F0Tdn.componentFamily.stock) : Lo3TileApart t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  have receiving : ∃d,Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d := by
    by_cases same : e=d
    · subst e
      exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hd⟩:=receiving
  exact noTilde_lo3_apart l (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde hd)

theorem tdn_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Tdn.ComponentOrient.tdn_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply tdn_lo3_source_apart u hu _ l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

theorem closed_lo3_apart (s : String) (hs :
    Tile.Construction.Labels.SourceLabelGrammar.Closed s) : Lo3Apart s := by
  intro mu p state r j equal
  rw [lo3_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state 3)) mu s hs r j equal

/-- Only the actual receiving zm face is queried. The genuine launch on
zp is retained; no all-face launch exclusion is asserted. -/
theorem trv_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Travel.TrvFamily.trvFamily.stock) (l : String)
    (face : t zm=some l) : Lo3Apart l := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with station | route
  · obtain ⟨p,s,b,q,hm⟩:=(Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp
      station
    obtain ⟨a,rfl⟩:=Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q t
        hm zm l face
    exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed
        _)
  · rcases Tile.Construction.Travel.TrvComponentOrient.route_cases t route with ⟨p,key,role,rfl⟩ | ⟨p,key,rfl⟩
    · simp only [Tile.Construction.Travel.TrvComponentOrient.roleTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel] at face
      obtain ⟨pi,hpi,rfl⟩:=Option.map_eq_some_iff.mp face
      have notLaunch : pi≠Tile.Construction.Family.SelectKeyedRoute.Port.launch := by
        intro equal
        subst pi
        rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role role) zm .launch hpi with
            ⟨equal,_⟩ | equal
        · cases equal
        · exact (by decide : (zm : Direction 3)≠zp) equal
      exact noTilde_lo3_apart _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p key pi
          notLaunch)
    · have empty : Tile.Construction.Travel.TrvComponentOrient.tail0Tile p key zm=none := by
        simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
            Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Travel.J.tail0RL]
        rfl
      rw [empty] at face
      cases face

theorem frozen_symm_zm (j : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow j.val)).symm zm=zm := by
  fin_cases j <;> rfl

theorem trv_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply,frozen_symm_zm] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply trv_lo3_source_apart u hu l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

theorem lo3_char7 (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList[7]?=some
        'n' := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem avoid_lo3_apart (s : String) (hs : AvoidAt s 7 'n') : Lo3Apart s := by
  intro mu p state r j equal
  obtain ⟨c,ne,hc⟩:=hs
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 7 'n'
      (lo3_char7 mu p state)
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j 7 c hc
  rw [lo3_frame] at equal
  rw [equal,h2] at h1
  exact ne (Option.some.inj h1)

theorem tdm_routeLabel_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (family : String) (fields : List String)
    (hf : AvoidAt ("c43-r1-"++family) 7 'n') :
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j mu family fields) := by
  apply avoid_lo3_apart
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed Tile.Construction.Passes.Tdm.Core.modeSpell
  repeat (first | assumption | apply avoid_append)

theorem tdm_private_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) :
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mu p n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mu p) ∧
    (∀ first, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p first)) ∧
    (∀ first n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mu p first n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westIn j mu p) ∧
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mu p n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mu p) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mu p) ∧
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mu p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply tdm_routeLabel_lo3
  all_goals first | exact ⟨'e',by decide,by decide⟩ | exact ⟨'r',by decide,by decide⟩

theorem tdm_reset_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) :
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mu p) := by
  apply avoid_lo3_apart
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
  repeat apply avoid_append
  exact ⟨'r',by decide,by decide⟩

theorem tdm_shear_lo3 (crossed : String) (k : Nat) :
    Lo3Apart (Tile.Construction.Family.F0Tdm.shearSpelling crossed k) := by
  apply avoid_lo3_apart
  dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
  repeat apply avoid_append
  exact ⟨'s',by decide,by decide⟩

theorem serial_zlo3 (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Lo3Apart incoming) (hedge : ∀n,Lo3Apart (edge n))
    (hg : d≠zm ∨ Lo3Apart g) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro l face
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at face
  split_ifs at face <;> simp_all <;>
    first | assumption | (subst face; exact hedge _) | (obtain ⟨_,rfl⟩:=face; exact hedge _)

theorem tdm_role_zlo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (role : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mu p role) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdm_private_lo3 j mu p
  have hR:=tdm_reset_lo3 j mu p
  cases role with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
    exact serial_zlo3 _ _ _ _ _ _ _ hR hTE (Or.inr hTF)
  | tailFork =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at face
    have equal : Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p true=l := by
      simpa only [if_neg (by decide : (zm : Direction 3)≠xp),if_pos rfl,ite_true,Option.some.injEq]
          using face
    rw [← equal]
    exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    exact serial_zlo3 _ _ _ _ _ _ _ (hLS true) (hLE true) (Or.inr hWI)
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    exact serial_zlo3 _ _ _ _ _ _ _ (hLS false) (hLE false) (Or.inr hWI)
  | west i =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile,
      if_neg (by decide : (zm : Direction 3)≠xp),if_neg (by decide : (zm : Direction 3)≠xm)] at face
    cases face
  | middleFork =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at face
    have equal : Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p false=l := by
      simpa only [if_neg (by decide : (zm : Direction 3)≠xp),if_pos rfl,ite_true,Option.some.injEq]
          using face
    rw [← equal]
    exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.headTile]
    exact serial_zlo3 _ _ _ _ _ _ _ hUS hHE (Or.inl (by decide))

theorem zlo3_with_some {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : ZLo3Apart t) (hg : Lo3Apart g) :
    ZLo3Apart (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.withFace] at face
  split_ifs at face
  · cases face; exact hg
  · exact ht l face

theorem zlo3_with_none {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : ZLo3Apart t) : ZLo3Apart (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.withFace] at face
  split_ifs at face
  exact ht l face

theorem zlo3_ite {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : ZLo3Apart a) (hb : ZLo3Apart b) : ZLo3Apart (if c then a else b) := by
  split <;> assumption

theorem tdm_shear_zlo3 (crossed : String) (k : Nat) (i o : Direction 3) :
    ZLo3Apart (Tile.Construction.Family.F0Tdm.shearBridgeTile crossed k i o) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at face
  split_ifs at face <;> cases face <;> exact tdm_shear_lo3 _ _

theorem tdm_base_zlo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (role : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteShear.baseTile j mu p role) := by
  have hr:=tdm_role_zlo3 j mu p
  have hLF : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p true i) :=
      fun i=>hr (.lowerFirst i)
  have hLM : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p false i) :=
      fun i=>hr (.lowerMiddle i)
  have hH : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.headTile j mu p i) :=
      fun i=>hr (.head i)
  cases role <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
      Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
    Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact tdm_shear_lo3 _ _
      | apply zlo3_ite | apply zlo3_with_none | apply zlo3_with_some)

theorem tdm_route_zlo3 (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : ZLo3Apart t := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change ZLo3Apart (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base role => exact tdm_base_zlo3 _ _ _ role
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
    split <;> exact zlo3_ite (tdm_shear_zlo3 _ _ _ _) (tdm_shear_zlo3 _ _ _ _)

theorem lo3_head (mu : Mode) (p : Parity) (state : DState) (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn lo3Heads
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) j) := by
  rw [lo3_frame]
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  obtain ⟨tail,ht⟩:=Tile.Construction.Passes.Delay.DepositCatalogSources.sourcePrefix_factor _ _
      (Tile.Construction.Passes.Delay.DepositFBoundary.dly_state_prefix state)
  have he : (Parity.even == Parity.even)=true := rfl
  have ho : (Parity.odd == Parity.even)=false := rfl
  cases p with
  | even =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,↓reduceIte,ht,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
    apply Tile.Construction.Family.OwnedCore.HeadIn.of_stemIn
    refine ⟨"c43-r1-north[north17[base,lo[e,e:kDLY.",by simp [lo3Heads],
        tail++",3]]]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,?_⟩
    simp only [String.append_assoc]
    rfl
  | odd =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,ho,↓reduceIte,ht,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
    apply Tile.Construction.Family.OwnedCore.HeadIn.of_stemIn
    refine ⟨"c43-r1-north[north17[base,lo[o,o:kDLY.",by simp [lo3Heads],
        tail++",3]]]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,?_⟩
    simp only [String.append_assoc]
    rfl

theorem lo3_seam_sep : ∀p∈Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p lo3Heads := by decide

theorem grammar_lo3_empty {P : List String} {k : Tile.Construction.Labels.Inventory.Fam}
    (grammar : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (sep : ∀p∈P,Tile.Construction.Family.OwnedCore.Sep p lo3Heads)
    (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar grammar sep lo3_seam_sep
    t stock e _ face (lo3_head mu p state r)

theorem catalog_lo3_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  cases k with
  | bgate j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j)
                  (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                              (by decide +kernel)))) mu p state r e
  | bgateSide s j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | cbp s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | cdprime j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
                  (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                              (by decide +kernel)))) mu p state r e
  | drp j => exact grammar_lo3_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | fan s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | fup s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | leg j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | originGate j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | originProbeRace j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | originRetCd j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | originSeal j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | q6d j => exact grammar_lo3_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | q6eStitch j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
          (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel)))) mu p state r e
  | race55 j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j)
                  (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                              (by decide +kernel)))) mu p state r e
  | ret j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | retSide s j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s
                      j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                 exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                     (by decide +kernel)))) mu p state r e
  | seed => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar)
              (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                          (by decide +kernel)))) mu p state r e
  | f j | q6e j | z10b j => cases hk

theorem side_lo3_apart (s : String) (side : Fin 4) :
    Lo3Apart (Tile.Construction.Labels.SourceSpell.side s side) := by
  intro mu p state r j equal
  rw [lo3_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state 3)) mu s r j side equal

theorem q6e_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨u,hu,d,a,ha,equal⟩:=Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _ face
  have rendered : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r=Tile.Construction.Labels.SourceSpell.frame a j := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed u hu d a ha with closed | ⟨b,rfl⟩
  · exact closed_lo3_apart a closed mu p state r j rendered
  · have side : b++"#side0"=Tile.Construction.Labels.SourceSpell.side b (0 : Fin 4) := by
      simp
          [Tile.Construction.Labels.SourceSpell.side,
          Tile.Construction.Labels.SourceSpell.suffix];rfl
    rw [side] at rendered
    exact side_lo3_apart b 0 mu p state r j rendered

theorem tdm_source_zlo3 (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) : ZLo3Apart t := by
  have hStation (hs : t∈Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t∈Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t∈Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : ZLo3Apart t := by
    obtain ⟨jm,mu,p,b,en,hen,rfl⟩:=Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t hs
    have oriented:=Tile.Construction.Passes.Tdm.LabelDir.station_oriented jm mu p b en hen
    intro l face
    have receiving : ∃d,Tile.Construction.Passes.Tdm.LabelDir.RecvM l d := by
      by_cases same : zm=en.ind
      · rw [same] at face
        exact ⟨_,oriented.1 l face⟩
      · exact ⟨_,oriented.2 zm l face same⟩
    obtain ⟨d,jm',mu',gamma,canonical,rfl,_⟩:=receiving
    intro nu p' state r k
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne
        (.north nu (.lo p' state 3)) jm' mu' gamma canonical r k
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((station | guide) | fork) | route
  · exact hStation (Or.inl station)
  · exact hStation (Or.inr (Or.inl guide))
  · exact hStation (Or.inr (Or.inr fork))
  · exact tdm_route_zlo3 t route

theorem tdm_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  have faces : (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun e s=>e=zm→∃a,Lo3Apart a ∧ Tile.Construction.Labels.SourceSpell.frame a j=s) := by
    intro i e s face he
    subst e
    change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) zm=some s at face
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
        Tile.Construction.Frames.Frozen.tile_apply,frozen_symm_zm] at face
    obtain ⟨a,ha,equal⟩:=Option.map_eq_some_iff.mp face
    exact ⟨a,tdm_source_zlo3 _ (Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily i) a ha,
      by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
          equal⟩
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn faces zm _
  intro occupied
  obtain ⟨a,away,equal⟩:=occupied rfl
  exact away mu p state r j equal.symm

theorem lo3_first (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList[0]?=some
        'c' := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem nonC_lo3_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Lo3Apart s := by
  intro mu p state r j equal
  rw [lo3_frame] at equal
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 0 'c'
      (lo3_first mu p state)
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j 0 c hs
  rw [equal,h2] at h1
  exact hc (Option.some.inj h1)

theorem namespace_lo3_apart (s : String) (c : Char) (hc : c≠'n')
    (hs : s.toList[7]?=some c) : Lo3Apart s :=
  avoid_lo3_apart s ⟨c,hc,hs⟩

theorem lo3_apart_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l=>Lo3Apart l))
    (hG : G.FaceLabelsIn (fun _ l=>Lo3Apart l)) :
    (F.union G).FaceLabelsIn (fun _ l=>Lo3Apart l) := by
  intro i e l face
  cases i with
  | inl i => exact hF i e l face
  | inr i => exact hG i e l face

theorem lo3_apart_of_stock {F : Tile.Construction.Family.Family String}
    (hF : ∀t∈F.stock,Lo3TileApart t) : F.FaceLabelsIn (fun _ l=>Lo3Apart l) :=
  fun i e l face=>hF _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l face

theorem z10_seed_lo3_apart : Tile.Construction.FrameZero.Seed.family.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  have leg (l : Tile.Construction.Labels.LegSource.Label) :
      Lo3Apart (Tile.Construction.Labels.LegSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply namespace_lo3_apart _ 'd' (by decide) <;>
      simp [Tile.Construction.Labels.LegSource.spell,String.toList_append]
  have root : Lo3Apart Tile.Construction.FrameZero.Seed.privateRootGlue := by
    apply nonC_lo3_apart _ 'D' (by decide)
    dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
    apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  apply lo3_apart_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e=some l) : Lo3Apart l := by
    obtain ⟨m,rfl⟩:=Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

theorem z10_drop_lo3_apart : Tile.Construction.FrameZero.Drop.family.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  have prefixed (g : String) : Lo3Apart (Tile.Construction.Prefix.DropSource.prefixLabel "DRP7"
      g) := by
    unfold Tile.Construction.Prefix.DropSource.prefixLabel
    split_ifs
    · apply namespace_lo3_apart _ 'D' (by decide)
      simp [String.toList_append]
    · apply nonC_lo3_apart _ 'D' (by decide)
      simp [String.toList_append]
  have bridge (g : String) (k : Nat) : Lo3Apart (Tile.Construction.Prefix.DropSource.bridgeLabel g
      k) := by
    apply nonC_lo3_apart _ 'D' (by decide)
    simp [Tile.Construction.Prefix.DropSource.bridgeLabel,String.toList_append]
  have launch : Lo3Apart (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; simp only
                            [Tile.Construction.Labels.DRPString.oldLaunch,Bool.false_eq_true,
                            ite_false]; (open Tile.Construction.Prefix in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel))))
  have port : Lo3Apart Tile.Construction.Labels.DRPString.portLabel :=
    closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                            [Tile.Construction.Labels.DRPString.portLabel]; (open Tile.Construction.Prefix in (
                                                                                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                    (by decide +kernel))))
  have privateLabel (g : String) : Lo3Apart ("DRP7_Q6SER_PRIVATE:"++g) := by
    apply nonC_lo3_apart _ 'D' (by decide)
    simp [String.toList_append]
  apply lo3_apart_union
  · apply lo3_apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
      (fun g hg=>hn (hg ▸ prefixed g))
      (fun g k hg=>hn (hg ▸ bridge g k))
      (fun hg=>hn (hg ▸ launch))] at hm
    exact Finset.notMem_empty _ hm
  · apply lo3_apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
      (fun hg=>hn (hg ▸ port))
      (fun g hg=>hn (hg ▸ privateLabel g))] at hm
    exact Finset.notMem_empty _ hm

theorem z10_working_lo3_apart (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String) (hl : Tile.Construction.Prefix.WorkingReset.faces r e=some l) :
        Lo3Apart l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m,rfl⟩ | rfl | rfl
  · exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
      (by (open Tile.Construction.Prefix in (
              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                  (by decide +kernel)))))
  · exact closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp
                                  only
                                  [Tile.Construction.Prefix.WorkingReset.resetEntry]; (open Tile.Construction.Prefix in (
                                                                                          exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))))
  · exact closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp
                                  only
                                  [Tile.Construction.Prefix.WorkingReset.returnEntry]; (open Tile.Construction.Prefix in (
                                                                                           exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                               (by decide +kernel))))

theorem z10_return_lo3_apart (p : Tile.Construction.Prefix.Return.Port) :
    Lo3Apart (Tile.Construction.Prefix.Return.spell p) := by
  apply closed_lo3_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,Tile.Construction.Prefix.Return.lab]
  all_goals first | (open Tile.Construction.Prefix in (
                        exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                            (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                                      (by (open Tile.Construction.Prefix in (
                                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                  (by decide +kernel))))

theorem z10_seal_lo3_apart (p : Tile.Construction.Prefix.SealLN.Port) :
    Lo3Apart (Tile.Construction.Prefix.SealLN.spell p) := by
  apply closed_lo3_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | (open Tile.Construction.Prefix in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                              (by (open Tile.Construction.Prefix in (
                                                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))))

theorem z10_core_lo3_apart : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_lo3_apart _ (q6_closed m)
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e=some l at h
    rw [←hr] at h
    exact z10_working_lo3_apart r e l h
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_return_lo3_apart m
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_seal_lo3_apart m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e=some l at h
    have base : ∀f m,(Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f=some m→Lo3Apart
        m := by
      intro f m hm
      obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
      exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped a).2
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m,hm,rfl⟩:=Option.map_eq_some_iff.mp h
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
        exact side_lo3_apart _ 0
      · exact base e l h
    · exact base e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped m).2

theorem z10b_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨a,ha,equal⟩:=Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e _
      face
  have away : Lo3Apart a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact z10_seed_lo3_apart i _ a hi
    · exact z10_drop_lo3_apart i _ a hi
    · exact z10_core_lo3_apart i _ a hi
  apply away mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

theorem prefixFinal_not_lo3 (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (d : Direction 3) (l : Label)
    (final : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a)=some (d,l))
    (mu : Mode) (p : Parity) (state : DState) : l≠.north mu (.lo p state 3) := by
  obtain ⟨ph,bit,first,last,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  rw [key] at final
  cases last <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
      Option.some.injEq,
    Prod.mk.injEq] at final
  all_goals obtain ⟨_,rfl⟩:=final
  all_goals intro equal; cases equal

theorem prefix_not_lo3 (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length)
        (e : Direction 3) (g : Label)
    (face : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e=some g)
    (mu : Mode) (p : Parity) (state : DState) : g≠.north mu (.lo p state 3) := by
  have hIn : (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key
      a)) : Label)≠.north mu (.lo p state 3) := by
    intro equal; cases equal
  have hEdge (n : Nat) : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) n≠.north mu (.lo p state 3) := by
    obtain ⟨ph,bit,first,last,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
    rw [key,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
    intro equal; cases equal
  obtain hin | hout | hfin:=Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i e g face
  · obtain ⟨_,equal⟩:=hin
    split_ifs at equal
    · exact equal ▸ hIn
    · exact equal ▸ hEdge _
  · obtain ⟨_,_,equal⟩:=hout
    exact equal ▸ hEdge _
  · exact prefixFinal_not_lo3 a e g hfin.2 mu p state

theorem removed_no_lo3 (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Delay.DepositRepairStock.E) (mu : Mode) (p : Parity)
        (state : DState)
    (r : Fin 4) (e : Direction 3) :
    t e≠some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r) := by
  intro face
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp owned
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i) e=_ at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  obtain ⟨rfl,_⟩:=dly_lo_preimage l mu p state 3 j r equal
  exact prefix_not_lo3 a i _ _ hl mu p state rfl

theorem fresh_ne_lo3 (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j r : Fin 4)
    (mu : Mode) (p : Parity) (state : DState) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f j≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r := by
  intro equal
  have h1:=Tile.Construction.Passes.Delay.DepositRepairInternal.freshRendered_first f j
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 0 'c'
      (lo3_first mu p state)
  rw [← lo3_frame] at h2
  rw [equal,h2] at h1
  cases h1

theorem new_lo3_empty (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairInternal.newFibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨owned,face⟩:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mp
      member
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      face with
    ⟨_,_,equal⟩ | ⟨n,equal⟩ | ⟨d,l,last,_,equal⟩
  · have contradiction:=(dly_lo_preimage _ mu p state 3 j r equal.symm).1
    cases contradiction
  · exact fresh_ne_lo3 _ j r mu p state equal.symm
  · have typed:=(dly_lo_preimage l mu p state 3 j r equal.symm).1
    exact prefixFinal_not_lo3 a d l last mu p state typed

theorem lo3_ne_oldFork (mu : Mode) (p : Parity) (state : DState)
    (r j : Fin 4) (oldParity : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j oldParity e≠
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces j oldParity e _ face
      with equal | equal | equal
  · exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.guide_closed
      oldParity) mu p state r j equal
  · exact side_lo3_apart _ 0 mu p state r j equal
  · exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.launch_closed
      oldParity) mu p state r j equal

theorem U5_lo3_eq (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j q _
    exact lo3_ne_oldFork mu p state r j q e
  · intro j q _
    unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
    split_ifs
    · intro face
      exact side_lo3_apart _ (j+2) mu p state r 2
        (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.seamLabel_eq] using
                (Option.some.inj face).symm)
    · exact lo3_ne_oldFork mu p state r j q e

theorem F_lo3_eq (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Family.F0.family j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r)) ∪
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))=_
  rw [trv_lo3_empty j r mu p state,lft_lo3_empty j r mu p state zm,
    tdm_lo3_empty j r mu p state,tdn_lo3_empty j r mu p state zm]
  simp
  rfl

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem old_lo3_fibre (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (t : PhysicalTile 3 String) :
    t∈Tile.Construction.Labels.Inventory.r5Inventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) ↔
    t=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state) := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp member
    obtain ⟨k,owned⟩:=(Tile.Construction.Family.Inventory.mem_stock
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp stock
    have familyMember : t∈(Tile.Construction.Labels.Inventory.r5Inventory.family k).fibre zm
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (.north mu (.lo p state 3)) r)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨owned,face⟩
    have notDeleted : ¬Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
      intro deleted
      obtain ⟨j,q,_,rfl⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp deleted
      exact lo3_ne_oldFork mu p state r j q zm face
    have installed:=Tile.Construction.Family.ExemptWorld.mem_installed_family_of_old owned
        notDeleted
    cases k with
    | f j =>
      change t∈(Tile.Construction.Family.F0.family j).fibre _ _ at familyMember
      rw [F_lo3_eq j r mu p state] at familyMember
      obtain ⟨rfl,equal⟩:=(dly_lo_component_fibre mu p state j r t).mp familyMember
      exact equal
    | q6e j =>
      change t∈(Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre _ _ at familyMember
      rw [q6e_lo3_empty j r mu p state zm] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | z10b j =>
      rw [z10b_lo3_empty j r mu p state zm] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | _ =>
      have occupied:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨installed,face⟩
      rw [catalog_lo3_empty _ trivial mu p state r zm] at occupied
      exact False.elim (Finset.notMem_empty t occupied)
  · rintro rfl
    have member:=(dly_lo_component_fibre mu p state r r _).mpr ⟨rfl,rfl⟩
    rw [← F_lo3_eq r r mu p state] at member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f
        r,stock⟩,face⟩

/-- The final head's actual receiving zm fibre keeps the complete original
DELAY reader tile, its state, mode and physical frame. Foreign launch
senders on zp are not discarded from the source inventory. -/
theorem star_lo3_fibre_proof (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state)} := by
  apply Finset.ext
  intro t
  rw [Finset.mem_singleton]
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory) (t:=t)).mp member
    rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp stock with
        ⟨old,_⟩ | new
    · have member : t∈Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.north mu (.lo p state 3)) r)) :=
        Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨old,face⟩
      rw [U5_lo3_eq mu p state r zm] at member
      exact (old_lo3_fibre mu p state r t).mp member
    · have member:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mpr
        ⟨new,face⟩
      rw [new_lo3_empty mu p state r zm] at member
      exact False.elim (Finset.notMem_empty t member)
  · intro equal
    have old:=(old_lo3_fibre mu p state r t).mpr equal
    rw [← U5_lo3_eq mu p state r zm] at old
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam) (t:=t)).mp old
    have notRemoved : t∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
      intro owned
      exact removed_no_lo3 t owned mu p state r zm face
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
      ⟨(Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mpr
          (Or.inl ⟨stock,notRemoved⟩),face⟩

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Prefix.EvenSourceLabels in
theorem solution :
    ∀ (mu : Mode) (p : Parity) (state : DState) (r : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state)} :=
  @Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre_proof
end
