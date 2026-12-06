-- Prove2me | solution 1 for Tile.Construction.Arm.Cube.env_face
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:16:40.410116+00:00
-- url     : https://prove2.me/submissions/88c86e3b-ff6d-4324-a963-1e4dd55bfae5

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.Footprint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

end Legs

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

end Tile.Construction.Chain.Footprint



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Chain.CrossSplit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.TemplatesAll (chainTemplates)

open Tile.Construction.Chain.RetentionHome (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)

open Tile.Construction.Chain.RetentionCommit (InCube place_eq_at blockIndex_at)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The site leg places pass `i` exactly as the crossing leg does. -/
theorem siteLeg_place (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    (siteLeg n s).leg.place i u = (leg n s).place i u := by
  cases s <;> rfl

theorem chain0_split (n : ℕ) : ∀ l ∈ chain0 n, LegSplit n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (4 : ℤ) ≤ i
            · right
              refine ⟨Site.c0tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain1_split (n : ℕ) : ∀ l ∈ chain1 n, LegSplit n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (1 : ℤ) ≤ i
            · right
              refine ⟨Site.c1tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain3_split (n : ℕ) : ∀ l ∈ chain3 n, LegSplit n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (hz n + 14) ≤ i
            · right
              refine ⟨Site.c3stage4, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3stage5, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

/-- **Every own-chain pass stays home or is a crossing-site pass** (every `n`, side,
leg, pass, template cell in the leg's box). -/
theorem chain_split (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_split n l hl side i u hlo hhi hu
  · exact chain1_split n l hl side i u hlo hhi hu
  · exact chain3_split n l hl side i u hlo hhi hu

end Tile.Construction.Chain.CrossSplit

open Tile.Construction.Chain.CrossSplit in
#print axioms passTemplates

open Tile.Construction.Chain.CrossSplit in
#print axioms chain_split



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- **CrossFace** (§2.3): if a crossing site's leg is a leg of the chain of bay `bay`, the site
crosses the face of that chain (`faceIdx (slotSite bay)`: `0, 1, 3`). -/
theorem crossFace (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) :
    Tile.Construction.Chain.RetentionCommit.faceIdx s' =
        Tile.Construction.Chain.RetentionCommit.faceIdx
        (Tile.Construction.Model.ServiceInstallLayout.slotSite bay) := by
  subst hs
  fin_cases bay <;> cases s' <;>
    simp [chainOf, chain0, chain1, chain3, Tile.Construction.Chain.CrossSplit.siteLeg]
        at hl ⊢ <;> rfl

/-- CrossFace in the form of `Tile.Construction.Chain.RetentionCommit.face`: the face of the
crossing is the exit side of the bay. -/
theorem crossFace_exit (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) (side : Fin 4) :
    Tile.Construction.Chain.RetentionCommit.face side s' =
        Tile.Construction.Model.ServiceInstallLayout.exitSide side bay := by
  simp only [Tile.Construction.Chain.RetentionCommit.face,
      Tile.Construction.Model.ServiceInstallLayout.exitSide, crossFace n bay hl hs]

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Arm.Cube
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **A standard pass cell of the chain of bay `bay`** is in the cube of its block `B` or in the
cube of the block across the chain's exit side. -/
theorem env_face_proof (n : ℕ) (B : Position 2) (s : ℕ) (bay : Fin 3)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ chainOf n bay) (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n)
        (hk : l.kind = .std)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B ∨
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed
          (destination (B, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) := by
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl' hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · left
    rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  · by_cases hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B
    · exact Or.inl hb
    right
    have hpl : l.leg.place i u = (Tile.Construction.Chain.RetentionHome.leg n s').place i u := by
      rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place]
    have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
        (Tile.Construction.Model.Repr.halfScale n)
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) (s % 4)) := by
      intro hin
      apply hb
      rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at, hpl]
      exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
    have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n ⟨s % 4, hsd⟩ s' i u h1 h2
        hu hout
    have hface : Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s' =
        exitSide ⟨s % 4, hsd⟩ bay :=
      crossFace_exit n bay hl hs' _
    rw [Tile.Construction.Model.ServiceInstallLayout.embed_destination, ← hface, place_mod,
        Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _
          (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s'), hpl]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)

end Tile.Construction.Arm.Cube



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Cube in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Model.ServiceInstallLayout (destination exitSide) in
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame) in
theorem solution :
    ∀ (n : ℕ) (B : Position 2) (s : ℕ) (bay : Fin 3)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ chainOf n bay) (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n)
        (hk : l.kind = .std)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u),
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B ∨
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed
          (destination (B, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) :=
  @Tile.Construction.Arm.Cube.env_face_proof
end
