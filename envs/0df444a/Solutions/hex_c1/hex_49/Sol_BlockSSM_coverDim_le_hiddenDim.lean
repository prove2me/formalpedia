-- Prove2me | solution 1 for BlockSSM.coverDim_le_hiddenDim
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:06:43.224189+00:00
-- url     : https://prove2.me/submissions/a286b315-05ba-44e4-a262-2aa09c5bbcfe

import Mathlib
import Definitions.hex_f0.hex_09.Def_BlockSSM_Tracker_Tracks
import Definitions.hex_0d.hex_92.Def_BlockSSM_Tracker_IsFiniteState
import Definitions.hex_20.hex_1e.Def_BlockSSM_coverDim

universe u

open BlockSSM

namespace P2M_c149eec8

open BlockSSM

/-! ### A criterion for `IrrepDegreesLE` -/

theorem irrepDegreesLE_of_proj {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (b : ℕ∞) {m : ℕ} (n : Fin m → ℕ) (hn : ∀ i, (n i : ℕ∞) ≤ b)
    (q : ∀ i, V →ₗ[ℂ] (Fin (n i) → ℂ))
    (hinj : ∀ v, (∀ i, q i v = 0) → v = 0)
    (hinv : ∀ h i v, q i v = 0 → q i (ρ h v) = 0) :
    IrrepDegreesLE ρ b := by
  intro W hW
  by_contra hcon
  have key : ∀ i, ∀ w ∈ W.toSubmodule, q i w = 0 := by
    intro i
    let K : Subrepresentation W.toRepresentation :=
      { toSubmodule := LinearMap.ker ((q i).comp W.toSubmodule.subtype)
        apply_mem_toSubmodule := fun h v hv => by
          simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            Submodule.coe_subtype] at hv ⊢
          exact hinv h i _ hv }
    rcases hW.eq_bot_or_eq_top K with hK | hK
    · exfalso
      apply hcon
      have h1 : LinearMap.ker ((q i).comp W.toSubmodule.subtype) = ⊥ :=
        congrArg Subrepresentation.toSubmodule hK
      have h2 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h1)
      rw [Module.finrank_fin_fun] at h2
      exact (Nat.cast_le.mpr h2).trans (hn i)
    · intro w hw
      have h1 : (⟨w, hw⟩ : W.toSubmodule) ∈ K.toSubmodule := by
        rw [show K = ⊤ from hK]; trivial
      have h2 : ((q i).comp W.toSubmodule.subtype) ⟨w, hw⟩ = 0 := h1
      simpa using h2
  have hbot : ∀ w ∈ W.toSubmodule, w = 0 := fun w hw => hinj w (fun i => key i w hw)
  have : (⊥ : Subrepresentation W.toRepresentation) = ⊤ := by
    apply Subrepresentation.ext
    apply le_antisymm bot_le
    intro x _
    have : (x : V) = 0 := hbot x x.2
    show x ∈ (⊥ : Submodule ℂ W.toSubmodule)
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  exact bot_ne_top this

/-! ### Linear parts of word maps -/

/-- block-diagonal linear maps -/
def BD {m : ℕ} {n : Fin m → ℕ} (L : State n →ₗ[ℂ] State n) : Prop :=
  ∀ i (x : State n), x i = 0 → L x i = 0

theorem BD.comp {m : ℕ} {n : Fin m → ℕ} {L₁ L₂ : State n →ₗ[ℂ] State n} (h₁ : BD L₁)
    (h₂ : BD L₂) : BD (L₁ ∘ₗ L₂) := fun i x hx => h₁ i _ (h₂ i x hx)

theorem BD.id' {m : ℕ} {n : Fin m → ℕ} : BD (LinearMap.id : State n →ₗ[ℂ] State n) :=
  fun _ _ hx => hx

variable {G : Type u} {b : ℕ∞}

noncomputable def stepLin (T : Tracker G b) (g : G) : State T.n →ₗ[ℂ] State T.n :=
  LinearMap.pi fun i => (Matrix.mulVecLin (T.A g i)).comp (LinearMap.proj i)

theorem stepLin_apply (T : Tracker G b) (g : G) (x : State T.n) (i : Fin T.m) :
    stepLin T g x i = (T.A g i).mulVec (x i) := rfl

theorem stepLin_BD (T : Tracker G b) (g : G) : BD (stepLin T g) := by
  intro i x hx
  rw [stepLin_apply, hx, Matrix.mulVec_zero]

noncomputable def wordLin (T : Tracker G b) : List G → (State T.n →ₗ[ℂ] State T.n)
  | [] => LinearMap.id
  | g :: s => (wordLin T s) ∘ₗ (stepLin T g)

theorem wordLin_BD (T : Tracker G b) (s : List G) : BD (wordLin T s) := by
  induction s with
  | nil => exact BD.id'
  | cons g s ih => exact ih.comp (stepLin_BD T g)

theorem step_sub (T : Tracker G b) (g : G) (x y : State T.n) :
    T.step g x - T.step g y = stepLin T g (x - y) := by
  funext i
  simp [Tracker.step, stepLin_apply, Matrix.mulVec_sub]

theorem wordMap_sub (T : Tracker G b) (s : List G) (x y : State T.n) :
    T.wordMap s x - T.wordMap s y = wordLin T s (x - y) := by
  induction s generalizing x y with
  | nil => rfl
  | cons g s ih =>
    show T.wordMap s (T.step g x) - T.wordMap s (T.step g y) = _
    rw [ih, step_sub]
    rfl

theorem wordMap_append (T : Tracker G b) (s t : List G) (x : State T.n) :
    T.wordMap (s ++ t) x = T.wordMap t (T.wordMap s x) := List.foldl_append ..

theorem wordProd_append {G : Type u} [Group G] (s t : List G) :
    wordProd (s ++ t) = wordProd t * wordProd s := by
  simp [wordProd, List.reverse_append, List.prod_append]

theorem wordProd_singleton {G : Type u} [Group G] (g : G) : wordProd [g] = g := by
  simp [wordProd]

theorem reach_inv (T : Tracker G b) (s : List G) {x : State T.n} (hx : x ∈ T.reach) :
    T.wordMap s x ∈ T.reach := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t ++ s, wordMap_append T t s T.h₀⟩

theorem h₀_mem_reach (T : Tracker G b) : T.h₀ ∈ T.reach := ⟨[], rfl⟩

/-! ### A word of minimal image -/

def IsMinWord (T : Tracker G b) (e : List G) : Prop :=
  ∀ e' : List G, (T.wordMap e '' T.reach).ncard ≤ (T.wordMap e' '' T.reach).ncard

theorem exists_minWord (T : Tracker G b) : ∃ e, IsMinWord T e := by
  obtain ⟨e, -, he⟩ := (InvImage.wf (fun e : List G => (T.wordMap e '' T.reach).ncard)
    wellFounded_lt).has_min Set.univ ⟨[], trivial⟩
  exact ⟨e, fun e' => not_lt.mp (he e' trivial)⟩

def Pset (T : Tracker G b) (e : List G) : Set (State T.n) := T.wordMap e '' T.reach

theorem Pset_finite (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    (Pset T e).Finite := Set.Finite.image _ hf

theorem mapsTo_P (T : Tracker G b) (e : List G) (w : List G) {p : State T.n}
    (hp : p ∈ Pset T e) : T.wordMap (w ++ e) p ∈ Pset T e := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨T.wordMap w (T.wordMap e x), reach_inv T w (reach_inv T e hx), ?_⟩
  rw [wordMap_append]

theorem image_P (T : Tracker G b) (e : List G) (he : IsMinWord T e) (hf : T.IsFiniteState)
    (w : List G) : T.wordMap (w ++ e) '' Pset T e = Pset T e := by
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨p, hp, rfl⟩
    exact mapsTo_P T e w hp
  · have : T.wordMap (w ++ e) '' Pset T e = T.wordMap (e ++ (w ++ e)) '' T.reach := by
      rw [Pset, Set.image_image]
      congr 1
      funext x
      simp only [wordMap_append]
    rw [this]
    exact he _
  · exact Pset_finite T e hf

noncomputable def sig (T : Tracker G b) (e : List G) (he : IsMinWord T e)
    (hf : T.IsFiniteState) (w : List G) : Equiv.Perm (Pset T e) :=
  haveI := (Pset_finite T e hf).to_subtype
  Equiv.ofBijective (fun p => ⟨T.wordMap (w ++ e) p, mapsTo_P T e w p.2⟩) (by
    rw [← Finite.surjective_iff_bijective]
    rintro ⟨q, hq⟩
    rw [← image_P T e he hf w] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨⟨p, hp⟩, rfl⟩)

theorem sig_apply (T : Tracker G b) (e : List G) (he : IsMinWord T e)
    (hf : T.IsFiniteState) (w : List G) (p : Pset T e) :
    (sig T e he hf w p : State T.n) = T.wordMap (w ++ e) p := rfl

/-! ### The group `H` -/

def Good [Group G] (T : Tracker G b) (e : List G) (τ : Equiv.Perm (Pset T e)) : Prop :=
  ∃ c : G, ∀ q : Pset T e, T.dec (τ q) = c * T.dec q

def AffInd (T : Tracker G b) (e : List G) (τ : Equiv.Perm (Pset T e)) : Prop :=
  ∃ L : State T.n →ₗ[ℂ] State T.n, BD L ∧
    ∀ p q : Pset T e, L ((p : State T.n) - q) = (τ p : State T.n) - (τ q : State T.n)

def S₀ [Group G] (T : Tracker G b) (e : List G) : Submonoid (Equiv.Perm (Pset T e)) where
  carrier := {τ | Good T e τ ∧ AffInd T e τ}
  one_mem' := ⟨⟨1, fun q => by simp⟩, ⟨LinearMap.id, BD.id', fun p q => by simp⟩⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨⟨c₁, hc₁⟩, ⟨L₁, hL₁, hτ₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨L₂, hL₂, hτ₂⟩⟩
    refine ⟨⟨c₁ * c₂, fun q => ?_⟩, ⟨L₁ ∘ₗ L₂, hL₁.comp hL₂, fun p q => ?_⟩⟩
    · simp only [Equiv.Perm.mul_apply]
      rw [hc₁, hc₂, mul_assoc]
    · simp only [Equiv.Perm.mul_apply, LinearMap.comp_apply]
      rw [hτ₂, hτ₁]

def S [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    Subgroup (Equiv.Perm (Pset T e)) where
  toSubmonoid := S₀ T e
  inv_mem' := fun {τ} hτ => by
    have := (Pset_finite T e hf).to_subtype
    have h1 : τ⁻¹ ∈ Subgroup.zpowers τ := inv_mem (Subgroup.mem_zpowers τ)
    rw [← mem_powers_iff_mem_zpowers] at h1
    exact (Submonoid.powers_le.mpr hτ) h1

theorem mem_S [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState)
    (τ : Equiv.Perm (Pset T e)) : τ ∈ S T e hf ↔ Good T e τ ∧ AffInd T e τ := Iff.rfl


/-! ### The surjection onto `G` -/

theorem h0P (T : Tracker G b) (e : List G) : T.wordMap e T.h₀ ∈ Pset T e :=
  Set.mem_image_of_mem _ (h₀_mem_reach T)

def pstar (T : Tracker G b) (e : List G) : Pset T e := ⟨T.wordMap e T.h₀, h0P T e⟩

noncomputable def psi [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    S T e hf →* G where
  toFun τ := T.dec ((τ : Equiv.Perm (Pset T e)) (pstar T e)) * (T.dec (pstar T e))⁻¹
  map_one' := by simp
  map_mul' := by
    intro τ₁ τ₂
    obtain ⟨⟨c₁, hc₁⟩, -⟩ := (mem_S T e hf _).mp τ₁.2
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [hc₁, hc₁]
    group

theorem sig_good [Group G] (T : Tracker G b) (ht : T.Tracks) (e : List G)
    (he : IsMinWord T e) (hf : T.IsFiniteState) (w : List G) :
    Good T e (sig T e he hf w) := by
  refine ⟨wordProd e * wordProd w, ?_⟩
  rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩⟩
  rw [sig_apply]
  have h1 : T.wordMap (w ++ e) (T.wordMap e (T.wordMap u T.h₀)) =
      T.wordMap (u ++ e ++ (w ++ e)) T.h₀ := by simp only [wordMap_append]
  have h2 : T.wordMap e (T.wordMap u T.h₀) = T.wordMap (u ++ e) T.h₀ := by
    simp only [wordMap_append]
  have ht' : ∀ s, T.dec (T.wordMap s T.h₀) = wordProd s := ht
  simp only [h1]
  simp only [h2, ht']
  simp only [wordProd_append, mul_assoc]

theorem sig_affInd (T : Tracker G b) (e : List G) (he : IsMinWord T e)
    (hf : T.IsFiniteState) (w : List G) : AffInd T e (sig T e he hf w) :=
  ⟨wordLin T (w ++ e), wordLin_BD T _, fun p q => by
    rw [sig_apply, sig_apply, wordMap_sub]⟩

theorem sig_mem [Group G] (T : Tracker G b) (ht : T.Tracks) (e : List G)
    (he : IsMinWord T e) (hf : T.IsFiniteState) (w : List G) :
    sig T e he hf w ∈ S T e hf :=
  ⟨sig_good T ht e he hf w, sig_affInd T e he hf w⟩

theorem psi_sig [Group G] (T : Tracker G b) (ht : T.Tracks) (e : List G)
    (he : IsMinWord T e) (hf : T.IsFiniteState) (w : List G) :
    psi T e hf ⟨sig T e he hf w, sig_mem T ht e he hf w⟩ = wordProd e * wordProd w := by
  show T.dec (sig T e he hf w (pstar T e) : State T.n) * (T.dec (pstar T e))⁻¹ = _
  rw [sig_apply]
  simp only [pstar]
  rw [← wordMap_append, ht, ht, wordProd_append, wordProd_append]
  group

theorem psi_surj [Group G] (T : Tracker G b) (ht : T.Tracks) (e : List G)
    (he : IsMinWord T e) (hf : T.IsFiniteState) : Function.Surjective (psi T e hf) := by
  intro g
  refine ⟨⟨sig T e he hf [(wordProd e)⁻¹ * g], sig_mem T ht e he hf _⟩, ?_⟩
  rw [psi_sig T ht e he hf, wordProd_singleton, mul_inv_cancel_left]

/-! ### The representation -/

def gen (T : Tracker G b) (e : List G) : Pset T e × Pset T e → State T.n :=
  fun pq => (pq.1 : State T.n) - pq.2

def U (T : Tracker G b) (e : List G) : Submodule ℂ (State T.n) :=
  Submodule.span ℂ (Set.range (gen T e))

theorem gen_mem_U (T : Tracker G b) (e : List G) (p q : Pset T e) :
    (p : State T.n) - q ∈ U T e := Submodule.subset_span ⟨(p, q), rfl⟩

theorem eqOn_U (T : Tracker G b) (e : List G) {L₁ L₂ : State T.n →ₗ[ℂ] State T.n}
    (h : ∀ p q : Pset T e, L₁ ((p : State T.n) - q) = L₂ ((p : State T.n) - q)) :
    ∀ u ∈ U T e, L₁ u = L₂ u := by
  intro u hu
  refine LinearMap.eqOn_span' (s := Set.range (gen T e)) ?_ hu
  rintro _ ⟨⟨p, q⟩, rfl⟩
  exact h p q

theorem mapsTo_U (T : Tracker G b) (e : List G) {τ : Equiv.Perm (Pset T e)}
    {L : State T.n →ₗ[ℂ] State T.n}
    (hL : ∀ p q : Pset T e, L ((p : State T.n) - q) = (τ p : State T.n) - (τ q : State T.n)) :
    ∀ u ∈ U T e, L u ∈ U T e := by
  intro u hu
  have : U T e ≤ (U T e).comap L := by
    rw [U, Submodule.span_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    show L ((p : State T.n) - q) ∈ U T e
    rw [hL]
    exact gen_mem_U T e _ _
  exact this hu

noncomputable def Lof [Group G] {T : Tracker G b} {e : List G} {hf : T.IsFiniteState}
    (τ : S T e hf) : State T.n →ₗ[ℂ] State T.n :=
  Classical.choose ((mem_S T e hf _).mp τ.2).2

theorem Lof_spec [Group G] {T : Tracker G b} {e : List G} {hf : T.IsFiniteState}
    (τ : S T e hf) : BD (Lof τ) ∧ ∀ p q : Pset T e,
      Lof τ ((p : State T.n) - q) =
        ((τ : Equiv.Perm (Pset T e)) p : State T.n) - ((τ : Equiv.Perm (Pset T e)) q : State T.n) :=
  Classical.choose_spec ((mem_S T e hf _).mp τ.2).2

noncomputable def rho0 [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    S T e hf →* (U T e →ₗ[ℂ] U T e) where
  toFun τ := (Lof τ).restrict (mapsTo_U T e (Lof_spec τ).2)
  map_one' := by
    refine LinearMap.ext fun ⟨u, hu⟩ => Subtype.ext ?_
    show Lof (1 : S T e hf) u = u
    refine eqOn_U T e (L₁ := Lof (1 : S T e hf)) (L₂ := LinearMap.id) (fun p q => ?_) u hu
    rw [(Lof_spec _).2]
    rfl
  map_mul' τ₁ τ₂ := by
    refine LinearMap.ext fun ⟨u, hu⟩ => Subtype.ext ?_
    show Lof (τ₁ * τ₂) u = Lof τ₁ (Lof τ₂ u)
    refine eqOn_U T e (L₁ := Lof (τ₁ * τ₂)) (L₂ := Lof τ₁ ∘ₗ Lof τ₂) (fun p q => ?_) u hu
    rw [(Lof_spec _).2, LinearMap.comp_apply, (Lof_spec τ₂).2, (Lof_spec τ₁).2]
    rfl

theorem rho0_apply [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState)
    (τ : S T e hf) (u : U T e) : ((rho0 T e hf τ u : U T e) : State T.n) = Lof τ u := rfl

theorem perm_eq_of_sub {E : Type*} [AddCommGroup E] [Module ℂ E] {P : Set E} [Finite P]
    [Nonempty P] (τ τ' : Equiv.Perm P)
    (h : ∀ p q : P, (τ p : E) - τ q = (τ' p : E) - τ' q) : τ = τ' := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨q₀⟩ := ‹Nonempty P›
  set c : E := (τ q₀ : E) - τ' q₀ with hc
  have h1 : ∀ p : P, (τ p : E) - τ' p = c := by
    intro p
    have := h p q₀
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    rw [hc, this]
  have h2 : ∑ p : P, ((τ p : E) - τ' p) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ (fun p => (p : E)),
      Equiv.sum_comp τ' (fun p => (p : E)), sub_self]
  have h3 : ∑ p : P, ((τ p : E) - τ' p) = (Fintype.card P : ℂ) • c := by
    rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have hc0 : c = 0 := by
    have : (Fintype.card P : ℂ) • c = 0 := h3 ▸ h2
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · exact h
  refine Equiv.ext fun p => Subtype.ext ?_
  have := h1 p
  rw [hc0, sub_eq_zero] at this
  exact this

theorem rho0_injective [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    Function.Injective (rho0 T e hf) := by
  intro τ₁ τ₂ h
  have := (Pset_finite T e hf).to_subtype
  have : Nonempty (Pset T e) := ⟨pstar T e⟩
  apply Subtype.ext
  apply perm_eq_of_sub
  intro p q
  have h1 := congrArg (fun f : U T e →ₗ[ℂ] U T e =>
    ((f ⟨_, gen_mem_U T e p q⟩ : U T e) : State T.n)) h
  change Lof τ₁ ((p : State T.n) - q) = Lof τ₂ ((p : State T.n) - q) at h1
  rwa [(Lof_spec τ₁).2, (Lof_spec τ₂).2] at h1

noncomputable def eqv (T : Tracker G b) (e : List G) :
    U T e ≃ₗ[ℂ] (Fin (Module.finrank ℂ (U T e)) → ℂ) := (Module.finBasis ℂ (U T e)).equivFun

noncomputable def rho [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    Representation ℂ (S T e hf) (Fin (Module.finrank ℂ (U T e)) → ℂ) where
  toFun τ := (eqv T e).toLinearMap ∘ₗ rho0 T e hf τ ∘ₗ (eqv T e).symm.toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp
  map_mul' τ₁ τ₂ := by
    refine LinearMap.ext fun x => ?_
    simp

theorem rho_symm [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState)
    (τ : S T e hf) (v : Fin (Module.finrank ℂ (U T e)) → ℂ) :
    (eqv T e).symm (rho T e hf τ v) = rho0 T e hf τ ((eqv T e).symm v) := by
  simp [rho]

theorem rho_injective [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    Function.Injective (rho T e hf) := by
  intro τ₁ τ₂ h
  apply rho0_injective T e hf
  refine LinearMap.ext fun u => ?_
  have h1 := congrArg (fun f : Module.End ℂ (Fin (Module.finrank ℂ (U T e)) → ℂ) =>
    (eqv T e).symm (f (eqv T e u))) h
  simp only [rho_symm, LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem rho_irr [Group G] (T : Tracker G b) (e : List G) (hf : T.IsFiniteState) :
    IrrepDegreesLE (rho T e hf) b := by
  refine irrepDegreesLE_of_proj (rho T e hf) b T.n T.n_le
    (fun i => (LinearMap.proj i) ∘ₗ (U T e).subtype ∘ₗ (eqv T e).symm.toLinearMap) ?_ ?_
  · intro v hv
    have h1 : (((eqv T e).symm v : U T e) : State T.n) = 0 := funext fun i => hv i
    have h2 : (eqv T e).symm v = 0 := Subtype.ext h1
    simpa using h2
  · intro τ i v hv
    change (((eqv T e).symm v : U T e) : State T.n) i = 0 at hv
    change (((eqv T e).symm (rho T e hf τ v) : U T e) : State T.n) i = 0
    rw [rho_symm, rho0_apply]
    exact (Lof_spec τ).1 i _ hv

end P2M_c149eec8

open P2M_c149eec8 in
theorem solution (G : Type u) [Group G] [Finite G] (b : ℕ∞) (hb : 1 ≤ b)
    (T : Tracker G b) (ht : T.Tracks) (hf : T.IsFiniteState) :
    coverDim G b ≤ (T.hiddenDim : ℕ∞) := by
  obtain ⟨e, he⟩ := exists_minWord T
  have := (Pset_finite T e hf).to_subtype
  have hd : coverDim G b ≤ (Module.finrank ℂ (U T e) : ℕ∞) := by
    apply sInf_le
    exact ⟨_, rfl, S T e hf, inferInstance, inferInstance, psi T e hf, rho T e hf,
      psi_surj T ht e he hf, rho_injective T e hf, rho_irr T e hf⟩
  refine hd.trans ?_
  have h1 := Submodule.finrank_le (U T e)
  have h2 : Module.finrank ℂ (State T.n) = T.hiddenDim := by
    simp [Tracker.hiddenDim, Module.finrank_pi_fintype]
  exact_mod_cast h1.trans h2.le
