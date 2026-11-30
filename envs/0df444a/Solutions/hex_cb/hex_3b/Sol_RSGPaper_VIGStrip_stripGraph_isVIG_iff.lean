-- Prove2me | solution 1 for RSGPaper.VIGStrip.stripGraph_isVIG_iff
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T21:12:19.754246+00:00
-- url     : https://prove2.me/submissions/7c597493-7960-47ee-8e1f-6fc6d842640a

import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

set_option autoImplicit false

namespace RSGPaper.VIGStrip

open RSGRecognition

private theorem hasNeighbor {V : Type} (G : SimpleGraph V) (u v : V) (d : ℕ)
    (noIsolated : ∀ x, ∃ y, G.Adj x y) (x : Vertex V d) :
    ∃ y, (stripGraph G u v d).Adj x y := by
  cases x with
  | inl x =>
    obtain ⟨y, edge⟩ := noIsolated x.2
    exact ⟨.inl (false, y), edge⟩
  | inr x => exact ⟨.inl (x.1, u), rfl, Or.inl rfl⟩

private theorem validOfMap {V : Type} (G : SimpleGraph V) (x : V)
    (neighbor : ∃ y, G.Adj x y) (f : V → V) (involutive : Function.Involutive f)
    (preserves : ∀ y z, G.Adj (f y) (f z) ↔ G.Adj y z)
    (fixes : f x = x) (moves : ∀ y, G.Adj x y → f y ≠ y) :
    ∃ g : GraphAut G, ValidAt G (.inl x) g := by
  let equiv : Equiv.Perm V := ⟨f, f, involutive, involutive⟩
  let aut : GraphAut G := ⟨equiv, preserves⟩
  refine ⟨aut, ?_, ?_, fixes, moves⟩
  · apply Subtype.ext
    apply Equiv.ext
    exact involutive
  · obtain ⟨y, edge⟩ := neighbor
    intro same
    apply moves y edge
    exact congrArg (fun a : GraphAut G => a.val y) same

private theorem exchange_involutive {V : Type} {G : SimpleGraph V} (g : GraphAut G)
    (squares : g * g = 1) : Function.Involutive g.val := by
  intro x
  exact congrArg (fun a : GraphAut G => a.val x) squares

private def liftExchange {V : Type} {d : ℕ} {G : SimpleGraph V} (g : GraphAut G) :
    Vertex V d → Vertex V d
  | .inl x => .inl (x.1, g.val x.2)
  | .inr x => .inr x

private theorem exchange_endpoint {V : Type} {G : SimpleGraph V} {u v : V} (g : GraphAut G)
    (squares : g * g = 1) (exchanges : g.val u = v) (x : V) :
    endpoint u v (g.val x) ↔ endpoint u v x := by
  have inv := exchange_involutive g squares
  have returns : g.val v = u := by rw [← exchanges]; exact inv u
  constructor
  · rintro (hu | hv)
    · right
      exact (inv x).symm.trans ((congrArg g.val hu).trans exchanges)
    · left
      exact (inv x).symm.trans ((congrArg g.val hv).trans returns)
  · rintro (rfl | rfl)
    · exact Or.inr exchanges
    · exact Or.inl returns

private theorem exchange_preserves {V : Type} {G : SimpleGraph V} {u v : V} {d : ℕ}
    (g : GraphAut G) (squares : g * g = 1) (exchanges : g.val u = v)
    (x y : Vertex V d) :
    (stripGraph G u v d).Adj (liftExchange g x) (liftExchange g y) ↔
      (stripGraph G u v d).Adj x y := by
  rcases x with x | x <;> rcases y with y | y
  · exact g.property x.2 y.2
  · exact and_congr_right' (exchange_endpoint g squares exchanges x.2)
  · exact and_congr_right' (exchange_endpoint g squares exchanges y.2)
  · rfl

private theorem exchange_movesStripNeighbors {V : Type} {G : SimpleGraph V} {u v : V} {d : ℕ}
    (g : GraphAut G) (squares : g * g = 1) (exchanges : g.val u = v) (distinct : u ≠ v)
    (strip : Bool × Bool × Fin (d + 1)) (x : Vertex V d)
    (edge : (stripGraph G u v d).Adj (.inr strip) x) : liftExchange g x ≠ x := by
  have returns : g.val v = u := by
    rw [← exchanges]
    exact exchange_involutive g squares u
  rcases x with ⟨layer, x⟩ | strip'
  · obtain ⟨_, hx | hx⟩ : layer = strip.1 ∧ endpoint u v x := edge
    · subst x
      intro same
      have stays : g.val u = u := congrArg Prod.snd (Sum.inl.inj same)
      exact distinct (stays.symm.trans exchanges)
    · subst x
      intro same
      exact distinct (returns.symm.trans (congrArg Prod.snd (Sum.inl.inj same)))
  · exact False.elim edge

private def flipUnless {V : Type} {d : ℕ} (keep : V → Prop) [DecidablePred keep]
    (crossStrips : Bool) : Vertex V d → Vertex V d
  | .inl x => .inl (if keep x.2 then x.1 else !x.1, x.2)
  | .inr x => .inr (if crossStrips then !x.1 else x.1,
      (if crossStrips then x.2.1 else !x.2.1), x.2.2)

private theorem flipUnless_involutive {V : Type} {d : ℕ} (keep : V → Prop)
    [DecidablePred keep] (crossStrips : Bool) :
    Function.Involutive (flipUnless (d := d) keep crossStrips) := by
  intro x
  rcases x with ⟨layer, x⟩ | ⟨layer, pairing, index⟩
  · by_cases saved : keep x <;> simp [flipUnless, saved]
  · cases crossStrips <;> simp [flipUnless]

private theorem flipUnless_preserves {V : Type} {G : SimpleGraph V} {u v : V} {d : ℕ}
    (keep : V → Prop) [DecidablePred keep] (crossStrips : Bool)
    (onEndpoint : ∀ x, endpoint u v x → (keep x ↔ crossStrips = false))
    (x y : Vertex V d) :
    (stripGraph G u v d).Adj (flipUnless keep crossStrips x) (flipUnless keep crossStrips y) ↔
      (stripGraph G u v d).Adj x y := by
  have across (old : Bool × V) (new : Bool × Bool × Fin (d + 1)) :
      (if keep old.2 then old.1 else !old.1) =
        (if crossStrips then !new.1 else new.1) ∧ endpoint u v old.2 ↔
        old.1 = new.1 ∧ endpoint u v old.2 := by
    by_cases atEnd : endpoint u v old.2
    · have rule := onEndpoint old.2 atEnd
      cases crossStrips <;> simp_all
    · simp [atEnd]
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · exact across x y
  · exact across y x
  · rfl

/-- An involution exchanging the two designated vertices gives a VIG. -/
theorem isVIG_of_exchange {V : Type} {G : SimpleGraph V} {u v : V} (d : ℕ)
    (distinct : u ≠ v) (noEdge : ¬ G.Adj u v) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (g : GraphAut G) (squares : g * g = 1) (exchanges : g.val u = v) :
    IsVIG (stripGraph G u v d) := by
  classical
  intro x
  rcases x with ⟨layer, x⟩ | strip
  · let node : Vertex V d := .inl (layer, x)
    have neighbor := hasNeighbor G u v d noIsolated node
    by_cases atEnd : endpoint u v x
    · refine validOfMap _ node neighbor (flipUnless (endpoint u v) false)
        (flipUnless_involutive (endpoint u v) false)
        (flipUnless_preserves (endpoint u v) false (fun y hy => by simp [hy])) ?_ ?_
      · simp [node, flipUnless, atEnd]
      · rintro (⟨layer', y⟩ | ⟨layer', pairing, index⟩) edge
        · have adjacency : G.Adj x y := edge
          have outside : ¬ endpoint u v y := by
            rintro (rfl | rfl)
            · rcases atEnd with rfl | rfl
              · exact G.irrefl adjacency
              · exact noEdge adjacency.symm
            · rcases atEnd with rfl | rfl
              · exact noEdge adjacency
              · exact G.irrefl adjacency
          cases layer' <;> simp [flipUnless, outside]
        · cases pairing <;> simp [flipUnless]
    · have endpointsUnprotected : ∀ y, endpoint u v y → (y = x ↔ true = false) := by
        intro y atEndpoint
        have different : y ≠ x := by
          rintro rfl
          exact atEnd atEndpoint
        simp [different]
      refine validOfMap _ node neighbor (flipUnless (fun y => y = x) true)
        (flipUnless_involutive (fun y => y = x) true)
        (flipUnless_preserves (fun y => y = x) true endpointsUnprotected) ?_ ?_
      · simp [node, flipUnless]
      · rintro (⟨layer', y⟩ | ⟨layer', pairing, index⟩) edge
        · have adjacency : G.Adj x y := edge
          have different : y ≠ x := adjacency.ne.symm
          cases layer' <;> simp [flipUnless, different]
        · cases layer' <;> simp [flipUnless]
  · let node : Vertex V d := .inr strip
    refine validOfMap _ node (hasNeighbor G u v d noIsolated node) (liftExchange g)
      ?_ (exchange_preserves g squares exchanges) rfl (exchange_movesStripNeighbors g squares exchanges distinct strip)
    have inv := exchange_involutive g squares
    intro x
    rcases x with ⟨layer, x⟩ | strip
    · exact congrArg (fun y : V => (.inl (layer, y) : Vertex V d)) (inv x)
    · rfl

def OpenTwins {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ z, G.Adj x z ↔ G.Adj y z

private abbrev TwinClass {V : Type} (G : SimpleGraph V) (x : V) := {y : V // OpenTwins G x y}

private theorem twins_map_iff {V : Type} {G : SimpleGraph V} (f : GraphAut G) (x y : V) :
    OpenTwins G (f.val x) (f.val y) ↔ OpenTwins G x y := by
  constructor
  · intro twins z
    exact (f.property x z).symm.trans ((twins (f.val z)).trans (f.property y z))
  · intro twins z
    obtain ⟨w, rfl⟩ := f.val.surjective z
    exact (f.property x w).trans ((twins w).trans (f.property y w).symm)

private theorem twin_card_map {V : Type} {G : SimpleGraph V} (f : GraphAut G) (x : V) :
    Nat.card (TwinClass G (f.val x)) = Nat.card (TwinClass G x) := by
  exact (Nat.card_congr (Equiv.subtypeEquiv f.val (fun y => (twins_map_iff f x y).symm))).symm

private theorem oldTwin_isOld {V : Type} {G : SimpleGraph V} {u v : V} {d : ℕ}
    (x : Bool × V) {y : V} (edge : G.Adj x.2 y)
    (z : TwinClass (stripGraph G u v d) (.inl x)) : ∃ old : Bool × V, z.val = .inl old := by
  rcases z with ⟨z | z, twins⟩
  · exact ⟨z, rfl⟩
  · have low : false = z.1 ∧ endpoint u v y := (twins (.inl (false, y))).mp edge
    have high : true = z.1 ∧ endpoint u v y := (twins (.inl (true, y))).mp edge
    exact Bool.false_ne_true (low.1.trans high.1.symm) |>.elim

private theorem oldTwin_small {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (noIsolated : ∀ x, ∃ y, G.Adj x y) (bounded : ∀ y, (G.neighborSet y).ncard ≤ d)
    (x : Bool × V) : Nat.card (TwinClass (stripGraph G u v d) (.inl x)) ≤ 2 * d := by
  classical
  obtain ⟨y, adjacent⟩ := noIsolated x.2
  let oldCoordinates (z : TwinClass (stripGraph G u v d) (.inl x)) : Bool × V :=
    Classical.choose (oldTwin_isOld x adjacent z)
  have oldCoordinates_eq (z : TwinClass (stripGraph G u v d) (.inl x)) :
      z.val = .inl (oldCoordinates z) := Classical.choose_spec (oldTwin_isOld x adjacent z)
  let coordinates (z : TwinClass (stripGraph G u v d) (.inl x)) : Bool × G.neighborSet y :=
    ((oldCoordinates z).1, ⟨(oldCoordinates z).2, by
      have twinEdge := (z.property (.inl (false, y))).mp adjacent
      rw [oldCoordinates_eq z] at twinEdge
      exact G.adj_symm twinEdge⟩)
  have injective : Function.Injective coordinates := by
    intro a b same
    apply Subtype.ext
    rw [oldCoordinates_eq a, oldCoordinates_eq b]
    congr 1
    have layers := congrArg (fun p : Bool × G.neighborSet y => p.1) same
    have labels := congrArg (fun p : Bool × G.neighborSet y => p.2.val) same
    exact Prod.ext layers labels
  apply le_trans (Nat.card_le_card_of_injective coordinates injective)
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  exact Nat.mul_le_mul_left 2 (bounded y)

private theorem stripTwin_large {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (strip : Bool × Bool × Fin (d + 1)) :
    2 * (d + 1) ≤ Nat.card (TwinClass (stripGraph G u v d) (.inr strip)) := by
  letI : Fintype V := Fintype.ofFinite V
  let slice (pairing : Bool × Fin (d + 1)) : TwinClass (stripGraph G u v d) (.inr strip) :=
    ⟨.inr (strip.1, pairing), by intro z; cases z <;> rfl⟩
  have injective : Function.Injective slice := by
    intro a b same
    have values : (.inr (strip.1, a) : Vertex V d) = .inr (strip.1, b) := congrArg Subtype.val same
    exact congrArg Prod.snd (Sum.inr.inj values)
  simpa [Nat.card_prod, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective slice injective

private theorem aut_mapsOld {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (noIsolated : ∀ x, ∃ y, G.Adj x y) (bounded : ∀ y, (G.neighborSet y).ncard ≤ d)
    (f : GraphAut (stripGraph G u v d)) (x : Bool × V) :
    ∃ y : Bool × V, f.val (.inl x) = .inl y := by
  cases image : f.val (.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr strip =>
    have small := oldTwin_small (u := u) (v := v) noIsolated bounded x
    have large := stripTwin_large (G := G) (u := u) (v := v) strip
    have same := twin_card_map f (.inl x)
    rw [image] at same
    omega

/-- A VIG witness at a strip vertex restricts to an involution of the old
two-copy graph and exchanges the designated vertices in that layer. -/
theorem extractOldExchange {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (noIsolated : ∀ x, ∃ y, G.Adj x y) (bounded : ∀ y, (G.neighborSet y).ncard ≤ d)
    (vig : IsVIG (stripGraph G u v d)) :
    ∃ f : Equiv.Perm (Bool × V), Function.Involutive f ∧
      (∀ x y, G.Adj (f x).2 (f y).2 ↔ G.Adj x.2 y.2) ∧
      f (false, u) = (false, v) := by
  classical
  let strip : Vertex V d := .inr (false, false, ⟨0, by omega⟩)
  obtain ⟨witness, squares, _, fixed, moves⟩ := vig strip
  let mapOld (x : Bool × V) : Bool × V :=
    Classical.choose (aut_mapsOld noIsolated bounded witness x)
  have mapOld_eq (x : Bool × V) : witness.val (.inl x) = .inl (mapOld x) :=
    Classical.choose_spec (aut_mapsOld noIsolated bounded witness x)
  have involutive : Function.Involutive mapOld := by
    intro x
    apply Sum.inl.inj
    rw [← mapOld_eq, ← mapOld_eq, exchange_involutive witness squares]
  let result : Equiv.Perm (Bool × V) := ⟨mapOld, mapOld, involutive, involutive⟩
  refine ⟨result, involutive, ?_, ?_⟩
  · intro x y
    change (stripGraph G u v d).Adj (.inl (mapOld x)) (.inl (mapOld y)) ↔
      (stripGraph G u v d).Adj (.inl x) (.inl y)
    rw [← mapOld_eq, ← mapOld_eq]
    exact witness.property (.inl x) (.inl y)
  · have isNeighbor : (stripGraph G u v d).Adj strip (.inl (false, u)) :=
      ⟨rfl, Or.inl rfl⟩
    have imageNeighbor := (witness.property strip (.inl (false, u))).mpr isNeighbor
    rw [fixed, mapOld_eq] at imageNeighbor
    change (mapOld (false, u)).1 = false ∧ endpoint u v (mapOld (false, u)).2 at imageNeighbor
    obtain ⟨layer, stays | exchanged⟩ := imageNeighbor
    · have same : mapOld (false, u) = (false, u) := Prod.ext layer stays
      have contradiction : witness.val (.inl (false, u)) = .inl (false, u) :=
        (mapOld_eq (false, u)).trans (congrArg Sum.inl same)
      exact (moves _ isNeighbor contradiction).elim
    · exact Prod.ext layer exchanged

end RSGPaper.VIGStrip

set_option autoImplicit false

namespace RSGPaper.VIGStrip

open RSGRecognition

private abbrev Fiber {V Q : Type} (project : V → Q) (q : Q) := {x : V // project x = q}

private theorem swap_preserves_fiber {V Q : Type} [DecidableEq V] (project : V → Q) {a b : V}
    (same : project a = project b) (x : V) : project (Equiv.swap a b x) = project x := by
  by_cases first : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using same.symm
  · by_cases second : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using same
    · rw [Equiv.swap_apply_of_ne_of_ne first second]

private theorem liftClassExchange {V Q : Type} [Finite V] [Finite Q]
    (project : V → Q) (q : Equiv.Perm Q) (involutive : Function.Involutive q)
    (cardinalities : ∀ c, Nat.card (Fiber project c) = Nat.card (Fiber project (q c)))
    {u v : V} (different : project u ≠ project v) (exchanges : q (project u) = project v) :
    ∃ f : V → V, Function.Involutive f ∧ f u = v ∧ ∀ x, project (f x) = q (project x) := by
  classical
  letI : ∀ c : Q, Fintype (Fiber project c) := fun _ => Fintype.ofFinite _
  let bijections (c : Q) : Fiber project c ≃ Fiber project (q c) :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using cardinalities c)
  let fromSigma := Equiv.sigmaFiberEquiv project
  let betweenFibers := fromSigma.symm.trans ((Equiv.sigmaCongr q bijections).trans fromSigma)
  have between_class (x : V) : project (betweenFibers x) = q (project x) := by
    exact (bijections (project x) ⟨x, rfl⟩).property
  have returns : q (project v) = project u := by rw [← exchanges]; exact involutive _
  have fromU : project (betweenFibers u) = project v := (between_class u).trans exchanges
  have fromV : project (betweenFibers v) = project u := (between_class v).trans returns
  let fixU := Equiv.swap (betweenFibers u) v
  let fixV := Equiv.swap (betweenFibers v) u
  let adjusted := betweenFibers.trans (fixU.trans fixV)
  have adjusted_class (x : V) : project (adjusted x) = q (project x) := by
    change project (fixV (fixU (betweenFibers x))) = _
    rw [swap_preserves_fiber project fromV, swap_preserves_fiber project fromU, between_class]
  have vNeImageV : v ≠ betweenFibers v := by
    intro same
    exact different (((congrArg project same).trans fromV).symm)
  have vNeu : v ≠ u := fun same => different (congrArg project same).symm
  have imageVNeImageU : betweenFibers v ≠ betweenFibers u := fun same =>
    different (fromV.symm.trans ((congrArg project same).trans fromU))
  have sendU : adjusted u = v := by
    change fixV (fixU (betweenFibers u)) = v
    rw [show fixU (betweenFibers u) = v from Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne vNeImageV vNeu]
  have sendV : adjusted v = u := by
    change fixV (fixU (betweenFibers v)) = u
    rw [Equiv.swap_apply_of_ne_of_ne imageVNeImageU vNeImageV.symm, Equiv.swap_apply_left]
  have inverse_sendU : adjusted.symm u = v := by rw [← sendV, Equiv.symm_apply_apply]
  have inverse_class (x : V) : project (adjusted.symm x) = q (project x) := by
    have h := adjusted_class (adjusted.symm x)
    rw [Equiv.apply_symm_apply] at h
    rw [h, involutive]
  letI : Fintype Q := Fintype.ofFinite Q
  let number (c : Q) := (Fintype.equivFin Q c).val
  have number_injective : Function.Injective number :=
    fun _ _ equal => (Fintype.equivFin Q).injective (Fin.ext equal)
  let lift (x : V) :=
    if number (project x) < number (q (project x)) then adjusted x
    else if number (q (project x)) < number (project x) then adjusted.symm x
    else x
  have fixed (x : V) (noForward : ¬ number (project x) < number (q (project x)))
      (noBackward : ¬ number (q (project x)) < number (project x)) : q (project x) = project x :=
    number_injective (le_antisymm (Nat.le_of_not_gt noForward) (Nat.le_of_not_gt noBackward))
  refine ⟨lift, ?_, ?_, ?_⟩
  · intro x
    dsimp only [lift]
    by_cases forward : number (project x) < number (q (project x))
    · rw [if_pos forward]
      have backwards : number (q (project (adjusted x))) < number (project (adjusted x)) := by
        rw [adjusted_class, involutive]
        exact forward
      rw [if_neg (not_lt.mpr backwards.le), if_pos backwards, Equiv.symm_apply_apply]
    · rw [if_neg forward]
      by_cases backward : number (q (project x)) < number (project x)
      · rw [if_pos backward]
        have forwards : number (project (adjusted.symm x)) < number (q (project (adjusted.symm x))) := by
          rw [inverse_class, involutive]
          exact backward
        rw [if_pos forwards, Equiv.apply_symm_apply]
      · rw [if_neg backward, if_neg forward, if_neg backward]
  · dsimp only [lift]
    split_ifs with forward backward
    · exact sendU
    · exact inverse_sendU
    · exact (different ((fixed u forward backward).symm.trans exchanges)).elim
  · intro x
    dsimp only [lift]
    split_ifs with forward backward
    · exact adjusted_class x
    · exact inverse_class x
    · exact (fixed x forward backward).symm

private def twinSetoid {V : Type} (G : SimpleGraph V) : Setoid V where
  r := OpenTwins G
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm,
    fun h₁ h₂ z => (h₁ z).trans (h₂ z)⟩

private abbrev TwinQuotient {V : Type} (G : SimpleGraph V) := Quotient (twinSetoid G)

private def classOf {V : Type} (G : SimpleGraph V) (x : V) : TwinQuotient G :=
  Quotient.mk (twinSetoid G) x

private theorem classOf_iff {V : Type} {G : SimpleGraph V} {x y : V} :
    classOf G x = classOf G y ↔ OpenTwins G x y :=
  ⟨Quotient.exact, fun h => @Quotient.sound V (twinSetoid G) x y h⟩

private theorem adjacency_of_twins {V : Type} {G : SimpleGraph V} {x x' y y' : V}
    (first : OpenTwins G x x') (second : OpenTwins G y y') : G.Adj x y ↔ G.Adj x' y' := by
  exact (first y).trans ((G.adj_comm x' y).trans ((second x').trans (G.adj_comm y' x')))

private theorem aut_of_involutive {V : Type} {G : SimpleGraph V} {u v : V}
    (f : V → V) (involutive : Function.Involutive f)
    (preserves : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y) (exchanges : f u = v) :
    ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v := by
  let g : GraphAut G := ⟨⟨f, f, involutive, involutive⟩, preserves⟩
  refine ⟨g, ?_, exchanges⟩
  apply Subtype.ext
  exact Equiv.ext involutive

private theorem twins_double_map {V : Type} {G : SimpleGraph V} (f : Equiv.Perm (Bool × V))
    (preserves : ∀ x y, G.Adj (f x).2 (f y).2 ↔ G.Adj x.2 y.2) (x y : Bool × V) :
    OpenTwins G x.2 y.2 ↔ OpenTwins G (f x).2 (f y).2 := by
  constructor
  · intro h z
    obtain ⟨w, preimage⟩ := f.surjective (false, z)
    have h' := (preserves x w).trans ((h w.2).trans (preserves y w).symm)
    simpa only [preimage] using h'
  · intro h z
    exact (preserves x (false, z)).symm.trans
      ((h (f (false, z)).2).trans (preserves y (false, z)))

private def fiberOfPair {V Q : Type} (project : V → Q) (q : Q) :
    Fiber (fun x : Bool × V => project x.2) q ≃ Bool × Fiber project q where
  toFun x := (x.val.1, ⟨x.val.2, x.property⟩)
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recover an exchanging involution on the original graph from one on its
two-copy blowup. The action on open-twin classes preserves their cardinalities. -/
theorem exchange_of_duplicate_exchange {V : Type} [Finite V] {G : SimpleGraph V} {u v : V}
    (f : Equiv.Perm (Bool × V)) (involutive : Function.Involutive f)
    (preserves : ∀ x y, G.Adj (f x).2 (f y).2 ↔ G.Adj x.2 y.2)
    (exchanges : f (false, u) = (false, v)) : ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v := by
  classical
  by_cases same : classOf G u = classOf G v
  · let swap := Equiv.swap u v
    have stays (x : V) : classOf G (swap x) = classOf G x := swap_preserves_fiber (classOf G) same x
    refine aut_of_involutive swap ?_ ?_ (Equiv.swap_apply_left _ _)
    · intro x
      exact congrArg (fun p : Equiv.Perm V => p x) (Equiv.swap_swap u v)
    · intro x y
      exact adjacency_of_twins (classOf_iff.mp (stays x)) (classOf_iff.mp (stays y))
  · let quotientMap : TwinQuotient G → TwinQuotient G := Quotient.map
      (fun x : V => (f (false, x)).2) (fun x y h => (twins_double_map f preserves (false, x) (false, y)).mp h)
    have class_map (x : Bool × V) : classOf G (f x).2 = quotientMap (classOf G x.2) := by
      change classOf G (f x).2 = classOf G (f (false, x.2)).2
      exact classOf_iff.mpr ((twins_double_map f preserves x (false, x.2)).mp (fun _ => Iff.rfl))
    have quotient_inv : Function.Involutive quotientMap := by
      intro c
      refine Quotient.inductionOn c ?_
      intro x
      change quotientMap (classOf G (f (false, x)).2) = classOf G x
      rw [← class_map (f (false, x)), involutive]
    let quotientPerm : Equiv.Perm (TwinQuotient G) := ⟨quotientMap, quotientMap, quotient_inv, quotient_inv⟩
    have class_exchange : quotientPerm (classOf G u) = classOf G v := by
      change classOf G (f (false, u)).2 = classOf G v
      rw [exchanges]
    have class_card (c : TwinQuotient G) :
        Nat.card (Fiber (classOf G) c) = Nat.card (Fiber (classOf G) (quotientPerm c)) := by
      let changeClass : Fiber (fun node : Bool × V => classOf G node.2) c ≃
          Fiber (fun node : Bool × V => classOf G node.2) (quotientPerm c) :=
        Equiv.subtypeEquiv f (fun x => by
          change classOf G x.2 = c ↔ classOf G (f x).2 = quotientPerm c
          rw [class_map]
          change _ ↔ quotientPerm (classOf G x.2) = quotientPerm c
          exact ⟨congrArg quotientPerm, fun equal => quotientPerm.injective equal⟩)
      have doubled := Nat.card_congr ((fiberOfPair (classOf G) c).symm.trans
        (changeClass.trans (fiberOfPair (classOf G) (quotientPerm c))))
      have two : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
      simp only [Nat.card_prod, two] at doubled
      omega
    obtain ⟨lift, lift_inv, lift_exchange, lift_class⟩ :=
      liftClassExchange (classOf G) quotientPerm quotient_inv class_card same class_exchange
    refine aut_of_involutive lift lift_inv ?_ lift_exchange
    intro x y
    have sameImage (z : V) : OpenTwins G (lift z) (f (false, z)).2 :=
      classOf_iff.mp (lift_class z)
    exact (adjacency_of_twins (sameImage x) (sameImage y)).trans (preserves (false, x) (false, y))

/-- The two-strip construction is VIG exactly when the source graph has an
involution exchanging the designated vertices. -/
private theorem stripGraphEquivalence {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} (d : ℕ)
    (distinct : u ≠ v) (noEdge : ¬ G.Adj u v) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (bounded : ∀ y, (G.neighborSet y).ncard ≤ d) :
    IsVIG (stripGraph G u v d) ↔ ∃ g : GraphAut G, g * g = 1 ∧ g.val u = v := by
  constructor
  · intro h
    obtain ⟨f, inv, adjacency, exchanges⟩ := extractOldExchange noIsolated bounded h
    exact exchange_of_duplicate_exchange f inv adjacency exchanges
  · rintro ⟨g, inv, exchanges⟩
    exact isVIG_of_exchange d distinct noEdge noIsolated g inv exchanges

end RSGPaper.VIGStrip

theorem solution {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} (d : ℕ)
    (distinct : u ≠ v) (noEdge : ¬ G.Adj u v) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (bounded : ∀ y, (G.neighborSet y).ncard ≤ d) :
    RSGPaper.IsVIG (RSGPaper.VIGStrip.stripGraph G u v d) ↔
      ∃ g : RSGRecognition.GraphAut G, g * g = 1 ∧ g.val u = v :=
  RSGPaper.VIGStrip.stripGraphEquivalence d distinct noEdge noIsolated bounded
